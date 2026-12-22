module
public import CommonwareCryptography.Gen.Funs
public import LawfulCheck.Result

/-! # Lanes: production's shards of chunks as vectors of elements

Production runs its schedules on shards of `w` chunks of 64 bytes, and the model
(`formal/environment/model`) on shards of one element. A chunk holds 32 elements: element `j` has
its low byte at `j` and its high byte at `j + 32`. So a view of `n` shards is `32 * w` vectors of
`n` elements: `lane v k` holds element `k` of every shard. The engine acts on every lane on its
own, exactly as the model acts on a vector.

This file has the definitions that the proofs of production share. `EngineSpecs.lean` states what
each operation of the `Scalar` engine and of `ShardsRefMut` does to the lanes. Checked; nothing
here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-! ## Names -/

/-- A chunk of 64 bytes, which holds 32 elements. -/
abbrev Chunk := Array Std.U8 64#usize

/-- Production's mutable view of a shard array. -/
abbrev View := engine.shards.ShardsRefMut

/-- Production's `Scalar` engine. -/
abbrev Eng := engine.engine_scalar.Scalar

/-- Production's exponentiation and logarithm tables. -/
abbrev ExpLog := engine.tables.ExpLog

/-- The skew table. -/
abbrev SkewT := Array Std.U16 65535#usize

/-- The element model of an array of shards. -/
abbrev Elements := formal.environment.model.elements.Elements

/-- The work buffer of the element model. -/
abbrev Work := formal.environment.model.rate.ElementWork

/-- The `Work` instance of the element model, on which `model.schedule` runs. -/
abbrev WInst :=
  formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork

/-- The two-layer butterflies of the element model. -/
abbrev QInst :=
  formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformQuads

/-- The butterflies of the element model. -/
abbrev BInst :=
  formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformButterflies

/-- The range operations of the element model. -/
abbrev XInst :=
  formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor

/-- The `Engine` instance of `Scalar`. -/
abbrev SInst :=
  engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine

/-- `&mut view[i]`. -/
abbrev indexMut :=
  engine.shards.ShardsRefMut.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut

/-- The `RangeBounds` instance of `start..end`. -/
abbrev RangeInst := core.ops.range.RangeBoundsRange Std.Usize

/-- The `RangeBounds` instance of `start..`. -/
abbrev RangeFromInst := core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize

/-- The zero chunk, as production writes it. -/
abbrev zeroChunk : Chunk := Array.repeat 64#usize 0#u8

/-- The clone instance with which production fills chunks. -/
abbrev CloneChunk := core.clone.CloneArray 64#usize core.clone.CloneU8

/-! ## Elements of chunks -/

/-- Element `j` of a chunk, for `j < 32`: the high byte `j + 32` above the low byte `j`. -/
def elemU (c : Chunk) (j : Nat) : Std.U16 :=
  ⟨((c.val[j + 32]!).bv ++ (c.val[j]!).bv : BitVec (8 + 8))⟩

/-- Element `k` of a list of chunks: element `k % 32` of chunk `k / 32`. -/
def elemAt (d : List Chunk) (k : Nat) : Std.U16 := elemU (d[k / 32]!) (k % 32)

/-- Element `k` of shard `i`, for shards of `w` chunks stored one after the other. -/
def laneAt (d : List Chunk) (w k i : Nat) : Std.U16 := elemU (d[i * w + k / 32]!) (k % 32)

/-- Element `k` of each of the `n` shards of `w` chunks. -/
def laneList (d : List Chunk) (n w k : Nat) : List Std.U16 :=
  (List.range n).map (laneAt d w k)

/-- Lane `k` of a view: element `k` of every shard. -/
def lane (v : View) (k : Nat) : alloc.vec.Vec Std.U16 :=
  .from (laneList v.data.val v.shard_count.val v.shard_chunk_count.val k)
    (by simp only [laneList, List.length_map, List.length_range]; scalar_tac)

/-- The number of lanes of a view: 32 for each chunk of a shard. -/
def lanes (v : View) : Nat := 32 * v.shard_chunk_count.val

/-- Lane `k` of a view, as the shards on which the model's transforms run. -/
def els (t : ExpLog) (v : View) (k : Nat) : Elements :=
  { data := lane v k, exp := t.exp, log := t.log }

/-- Lane `k` of a view, as the work buffer on which the model's schedules run. -/
def work (t : ExpLog) (sk : SkewT) (v : View) (k : Nat) : Work :=
  { elements := els t v k, skew := sk }

/-! ## Views -/

/-- A view holds exactly its shards, as `ShardsRefMut::new` ensures. -/
def WF (v : View) : Prop :=
  v.data.val.length = v.shard_count.val * v.shard_chunk_count.val

/-- `v'` is `v` with other bytes: the dimensions are the same. -/
def Upd (v v' : View) : Prop :=
  v'.shard_count = v.shard_count ∧ v'.shard_chunk_count = v.shard_chunk_count ∧
    v'.data.val.length = v.data.val.length

/-- What the last component of every function that takes `&mut ShardsRefMut<'_>` gives back when
the reborrow of the view `v` ends with the view `u`: `v` with the data of `u`. -/
def Back (v : View) (back : View → View) : Prop := ∀ u, back u = { v with data := u.data }

/-- The operation that turned `v` into `v'` acts on every lane as `op` acts in the model. -/
def Refines (t : ExpLog) (sk : SkewT) (v v' : View) (op : Work → RustM Work) : Prop :=
  ∀ k < lanes v, op (work t sk v k) = .ok (work t sk v' k)

theorem Upd.refl (v : View) : Upd v v := ⟨rfl, rfl, rfl⟩

theorem Upd.trans {a b c : View} (h1 : Upd a b) (h2 : Upd b c) : Upd a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Upd.symm {a b : View} (h : Upd a b) : Upd b a := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Upd.wf {v v' : View} (h : Upd v v') (hv : WF v) : WF v' := by
  unfold WF at *
  rw [h.1, h.2.1, h.2.2, hv]

theorem Upd.lanes {v v' : View} (h : Upd v v') :
    production.lanes v' = production.lanes v := by
  unfold production.lanes
  rw [h.2.1]

/-- A view is its dimensions and its data. The loops of production pass these on their own. -/
theorem View.eta (v : View) :
    ({ shard_count := v.shard_count, shard_chunk_count := v.shard_chunk_count,
       data := v.data } : View) = v := rfl

/-- `v'` is `v` with the data of `v'`. -/
theorem Upd.eq {v v' : View} (h : Upd v v') : { v with data := v'.data } = v' := by
  obtain ⟨n, w, d⟩ := v
  obtain ⟨n', w', d'⟩ := v'
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 h2
  subst h1 h2
  rfl

theorem Back.data {v : View} {back : View → View} (h : Back v back) (u : View) :
    (back u).data = u.data := by rw [h]

/-- Two operations in a row act as the model's operations in a row. -/
theorem Refines.trans {t : ExpLog} {sk : SkewT} {a b c : View} {f g : Work → RustM Work}
    (hu : Upd a b) (h1 : Refines t sk a b f) (h2 : Refines t sk b c g) :
    Refines t sk a c (fun e => do let e' ← f e; g e') := by
  intro k hk
  show (do let e' ← f (work t sk a k); g e') = _
  rw [h1 k hk, bind_tc_ok]
  exact h2 k (by rw [hu.lanes]; exact hk)

/-! ## Lengths and entries -/

@[simp] theorem laneList_length (d : List Chunk) (n w k : Nat) :
    (laneList d n w k).length = n := by simp [laneList]

theorem laneList_getElem (d : List Chunk) (n w k i : Nat) (h : i < (laneList d n w k).length) :
    (laneList d n w k)[i] = laneAt d w k i := by simp [laneList]

theorem laneList_getElem! (d : List Chunk) (n w k i : Nat) (h : i < n) :
    (laneList d n w k)[i]! = laneAt d w k i := by
  rw [getElem!_pos _ _ (by simpa using h), laneList_getElem]

theorem lane_val (v : View) (k : Nat) :
    (lane v k).val = laneList v.data.val v.shard_count.val v.shard_chunk_count.val k := by
  simp [lane]

@[simp] theorem lane_length (v : View) (k : Nat) :
    (lane v k).val.length = v.shard_count.val := by rw [lane_val, laneList_length]

/-- Entry `i` of lane `k`: element `k` of shard `i`. -/
theorem lane_getElem! (v : View) (k i : Nat) (h : i < v.shard_count.val) :
    (lane v k).val[i]! = laneAt v.data.val v.shard_chunk_count.val k i := by
  rw [lane_val, laneList_getElem! _ _ _ _ _ h]

theorem lane_getElem (v : View) (k i : Nat) (h : i < (lane v k).val.length) :
    (lane v k).val[i] = laneAt v.data.val v.shard_chunk_count.val k i := by
  rw [← getElem!_pos (lane v k).val i h, lane_getElem! _ _ _ (by simpa using h)]

/-- A vector is a lane when its entries are. -/
theorem eq_lane (x : alloc.vec.Vec Std.U16) (v : View) (k : Nat)
    (hl : x.val.length = v.shard_count.val)
    (h : ∀ i < v.shard_count.val, x.val[i]! = laneAt v.data.val v.shard_chunk_count.val k i) :
    x = lane v k := by
  apply alloc.vec.Vec.ext
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  have hi : i < v.shard_count.val := by omega
  rw [lane_getElem, ← h i hi, getElem!_pos x.val i h1]

/-- Two views of the same dimensions have equal lanes when their entries are equal. -/
theorem lane_congr {v v' : View} (h : v'.shard_count = v.shard_count) (k : Nat)
    (he : ∀ i < v.shard_count.val, laneAt v'.data.val v'.shard_chunk_count.val k i =
      laneAt v.data.val v.shard_chunk_count.val k i) : lane v' k = lane v k := by
  apply eq_lane
  · simp [h]
  · intro i hi
    rw [lane_getElem! _ _ _ (by rw [h]; exact hi), he i hi]

/-! ## Extensionality -/

/-- The bytes of an element. -/
theorem elemU_inj (a b : Chunk) (j : Nat) (h : elemU a j = elemU b j) :
    a.val[j]! = b.val[j]! ∧ a.val[j + 32]! = b.val[j + 32]! := by
  unfold elemU at h
  have h' := congrArg UScalar.bv h
  dsimp only at h'
  have e1 := congrArg (BitVec.extractLsb' 0 8) h'
  have e2 := congrArg (BitVec.extractLsb' 8 8) h'
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at e1
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at e2
  exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat e1),
    UScalar.eq_of_val_eq (congrArg BitVec.toNat e2)⟩

/-- Chunks with the same 32 elements are equal. -/
theorem chunk_ext (a b : Chunk) (h : ∀ j < 32, elemU a j = elemU b j) : a = b := by
  have la : a.val.length = 64 := by simp
  have lb : b.val.length = 64 := by simp
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by omega)
  intro i h1 h2
  rw [← getElem!_pos a.val i h1, ← getElem!_pos b.val i h2]
  by_cases hi : i < 32
  · exact (elemU_inj a b i (h i hi)).1
  · have := (elemU_inj a b (i - 32) (h _ (by omega))).2
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- Lists of `w` chunks with the same `32 * w` elements are equal. -/
theorem chunks_ext (a b : List Chunk) (hl : a.length = b.length)
    (h : ∀ k < 32 * a.length, elemAt a k = elemAt b k) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← getElem!_pos a i h1, ← getElem!_pos b i h2]
  apply chunk_ext
  intro j hj
  have := h (32 * i + j) (by omega)
  unfold elemAt at this
  rwa [show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega] at this

/-- Views of the same dimensions with the same lanes are equal. -/
theorem view_ext {v v' : View} (hv : WF v) (hu : Upd v v')
    (h : ∀ k < lanes v, lane v' k = lane v k) : v' = v := by
  have hd : v'.data = v.data := by
    apply Slice.ext
    apply chunks_ext _ _ hu.2.2
    intro k hk
    rw [hu.2.2, hv] at hk
    have hw : 0 < v.shard_chunk_count.val := by
      rcases Nat.eq_zero_or_pos v.shard_chunk_count.val with h0 | h0
      · rw [h0] at hk; omega
      · exact h0
    have hq : k / 32 < v.shard_count.val * v.shard_chunk_count.val := by omega
    have hi : k / 32 / v.shard_chunk_count.val < v.shard_count.val :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
    have hm : k / 32 % v.shard_chunk_count.val < v.shard_chunk_count.val := Nat.mod_lt _ hw
    have e := h (32 * (k / 32 % v.shard_chunk_count.val) + k % 32) (by unfold lanes; omega)
    have e1 := congrArg (fun x : alloc.vec.Vec Std.U16 =>
      x.val[k / 32 / v.shard_chunk_count.val]!) e
    rw [lane_getElem! _ _ _ (by rw [hu.1]; exact hi), lane_getElem! _ _ _ hi, hu.2.1] at e1
    unfold laneAt at e1
    rw [show (32 * (k / 32 % v.shard_chunk_count.val) + k % 32) / 32 =
        k / 32 % v.shard_chunk_count.val by omega,
      show (32 * (k / 32 % v.shard_chunk_count.val) + k % 32) % 32 = k % 32 by omega,
      Nat.div_add_mod'] at e1
    exact e1
  rw [← hu.eq, hd]

/-! ## The engine -/

/-- What the proofs need of a `Scalar` value: its tables are the ones that the model's generators
build from the tables `t` of `model.tables.new_exp_log`. `Scalar::new` returns such a value. -/
structure EngineOk (e : Eng) (t : ExpLog) : Prop where
  /-- `t` holds the exponentials and the logarithms. -/
  tables : formal.environment.model.tables.new_exp_log = .ok t
  /-- The skew table is `new_skew`'s. -/
  skew : formal.environment.model.tables.new_skew t.exp t.log = .ok e.skew
  /-- Entry `l` of the nibble tables is `mul16_entry`'s for the logarithm `l`. -/
  mul16 : ∀ l : Std.U16,
    formal.environment.model.tables.mul16_entry l t.exp t.log = .ok (e.mul16.val[l.val]!)

/-- The product of `x` and the element with logarithm `l`: what `tables::mul` returns, which
always succeeds (`mul_eq` of `EngineSpecs.lean`). -/
def mulU (t : ExpLog) (x l : Std.U16) : Std.U16 :=
  match (engine.tables.mul x l t.exp t.log).match with
  | .ok y => y
  | _ => 0#u16

end
end
end commonware_cryptography.reed_solomon.production
