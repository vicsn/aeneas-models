module
public import CommonwareCryptography.ReedSolomon.Production.Steps

/-! # Production's operations on slices of chunks

`utils::xor`, `Scalar::mul_add`, `Scalar::mul` and `fill` act element by element: `xor.lanes`,
`mul_add.lanes`, `mul.lanes` and `fill_zero.lanes`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.scalar
@[expose] public section
noncomputable section

/-! ## Loops that rewrite a slice -/

/-- `s'` is `s` with `F j` at every index `j` from `i` on. -/
def Rewrites {T : Type} [Inhabited T] (F : Nat → T) (i : Nat) (s s' : Slice T) : Prop :=
  s'.val.length = s.val.length ∧
    ∀ j < s.val.length, s'.val[j]! = if i ≤ j then F j else s.val[j]!

/-- The end of a loop: every index is rewritten. -/
theorem Rewrites.done {T : Type} [Inhabited T] (F : Nat → T) (i : Nat) (s : Slice T)
    (h : s.val.length ≤ i) : Rewrites F i s s := by
  refine ⟨rfl, fun j hj => ?_⟩
  rw [ite_eq_right (by omega)]

/-- One turn of a loop: the turns after it rewrite from `i + 1` on, and the back function of the
iterator writes index `i`. -/
theorem Rewrites.step {T : Type} [Inhabited T] (F : Nat → T) (i : Nat) (s s' : Slice T)
    (hi : i < s.val.length) (h : Rewrites F (i + 1) s s') :
    Rewrites F i s (s'.setAtNat i (F i)) := by
  obtain ⟨hl, hv⟩ := h
  refine ⟨by rw [← hl]; exact Slice.setAtNat_length _ _ _, fun j hj => ?_⟩
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by show i < s'.val.length; omega)]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left (by omega), hji]
  · rw [ite_eq_right hji, hv j hj]
    by_cases h2 : i + 1 ≤ j
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ## XOR -/

theorem xor_loop0_loop0.spec (n : Nat) (a : core.slice.iter.IterMut Std.U8)
    (back : core.slice.iter.IterMut Std.U8 → core.slice.iter.IterMut Std.U8)
    (b : core.slice.iter.Iter Std.U8) (hn : a.slice.val.length - a.i = n)
    (hl : a.slice.val.length = b.slice.val.length) (hi : a.i = b.i) :
    ∃ im, engine.utils.xor_loop0_loop0 a back b = .ok (back im) ∧
      Rewrites (fun j => a.slice.val[j]! ^^^ b.slice.val[j]!) a.i a.slice im.slice := by
  induction n generalizing a back b with
  | zero =>
    unfold engine.utils.xor_loop0_loop0
    rw [next_mut_none a (by omega)]
    exact ⟨a, by simp, Rewrites.done _ _ _ (by omega)⟩
  | succ n ih =>
    unfold engine.utils.xor_loop0_loop0
    rw [next_mut_some a (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_some b (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_some,
      U8.Insts.CoreOpsBitBitXorAssignShared0U8.bitxor_assign]
    obtain ⟨im, h1, h2⟩ := ih { a with i := a.i + 1 } _ { b with i := b.i + 1 }
      (by dsimp only; omega) hl (by dsimp only; omega)
    rw [h1]
    refine ⟨_, rfl, ?_⟩
    have := Rewrites.step _ _ _ _ (show a.i < a.slice.val.length by omega) h2
    rw [← hi]
    exact this

/-- The chunk that `xor` writes. -/
def xorChunk (v y : Chunk) : Chunk :=
  .from ((List.range 64).map fun j => v.val[j]! ^^^ y.val[j]!) (by simp)

theorem xorChunk_get (v y : Chunk) (j : Nat) (hj : j < 64) :
    (xorChunk v y).val[j]! = v.val[j]! ^^^ y.val[j]! := by
  unfold xorChunk
  rw [Array.from_val, getElem!_pos _ j (by simpa using hj)]
  simp

theorem xorChunk_elem (v y : Chunk) (j : Nat) (hj : j < 32) :
    elemU (xorChunk v y) j = elemU v j ^^^ elemU y j := by
  rw [elemU_eq, elemU_eq, elemU_eq, xorChunk_get _ _ _ (by omega), xorChunk_get _ _ _ (by omega),
    pair_xor]

theorem chunk_slice_val (v : Chunk) : (Array.to_slice v).val = v.val := by
  unfold Array.to_slice
  rw [Slice.from_val]

theorem xor_loop0.spec (n : Nat) (a : core.slice.iter.IterMut Chunk)
    (back : core.slice.iter.IterMut Chunk → core.slice.iter.IterMut Chunk)
    (b : core.slice.iter.Iter Chunk) (hn : a.slice.val.length - a.i = n)
    (hl : a.slice.val.length = b.slice.val.length) (hi : a.i = b.i) :
    ∃ im, engine.utils.xor_loop0 a back b = .ok (back im) ∧
      Rewrites (fun j => xorChunk a.slice.val[j]! b.slice.val[j]!) a.i a.slice im.slice := by
  induction n generalizing a back b with
  | zero =>
    unfold engine.utils.xor_loop0
    rw [next_mut_none a (by omega)]
    exact ⟨a, by simp, Rewrites.done _ _ _ (by omega)⟩
  | succ n ih =>
    unfold engine.utils.xor_loop0
    rw [next_mut_some a (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_some b (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, lift, Array.to_slice_mut,
      core.slice.Slice.iter_mut, core.slice.Slice.iter]
    have l1 : (a.slice.val[a.i]!).val.length = 64 := by simp
    have l2 : (b.slice.val[b.i]!).val.length = 64 := by simp
    obtain ⟨im1, e1, r1⟩ := xor_loop0_loop0.spec 64
      { slice := Array.to_slice a.slice.val[a.i]! } (fun im => im)
      { slice := Array.to_slice b.slice.val[b.i]!, i := 0 }
      (by simp only [chunk_slice_val]; omega) (by simp only [chunk_slice_val]; omega) rfl
    rw [e1]
    simp only [Std.bind_ok]
    have hc : Array.from_slice a.slice.val[a.i]! im1.slice =
        xorChunk a.slice.val[a.i]! b.slice.val[b.i]! := by
      obtain ⟨rl, rv⟩ := r1
      simp only [chunk_slice_val] at rl rv
      have hlen : im1.slice.val.length = 64 := by omega
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ hlen]
      apply List.ext_getElem (by simp [hlen])
      intro j h1 h2
      rw [← getElem!_pos im1.slice.val j h1, ← getElem!_pos _ j h2, xorChunk_get _ _ _ (by omega),
        rv j (by omega), ite_eq_left (Nat.zero_le _)]
    rw [hc]
    obtain ⟨im, h1, h2⟩ := ih { a with i := a.i + 1 } _ { b with i := b.i + 1 }
      (by dsimp only; omega) hl (by dsimp only; omega)
    rw [h1]
    refine ⟨_, rfl, ?_⟩
    have := Rewrites.step _ _ _ _ (show a.i < a.slice.val.length by omega) h2
    rw [← hi]
    exact this

/-- What a loop from index zero leaves, element by element. -/
theorem rewrites_elemAt (F : Nat → Chunk) (s s' : Slice Chunk) (h : Rewrites F 0 s s') (k : Nat)
    (hk : k < 32 * s.val.length) : elemAt s'.val k = elemU (F (k / 32)) (k % 32) := by
  unfold elemAt
  rw [h.2 _ (by omega), ite_eq_left (Nat.zero_le _)]

/-- `utils::xor` adds element by element. -/
theorem xor.lanes (xs ys : Slice Chunk) (h : xs.val.length = ys.val.length) :
    engine.utils.xor xs ys ⦃ r => r.val.length = xs.val.length ∧
      ∀ k < 32 * xs.val.length, elemAt r.val k = elemAt xs.val k ^^^ elemAt ys.val k ⦄ := by
  unfold engine.utils.xor
  have hl : Slice.len xs = Slice.len ys := UScalar.eq_of_val_eq (by simpa using h)
  simp only [hl, massert, ite_true, Std.bind_ok, core.slice.Slice.iter_mut, core.slice.Slice.iter,
    uncurry_apply_pair]
  obtain ⟨im, e, r⟩ := xor_loop0.spec _ { slice := xs } (fun im => im) { slice := ys, i := 0 } rfl h rfl
  rw [e]
  simp only [Std.bind_ok, WP.spec_ok]
  refine ⟨r.1, fun k hk => ?_⟩
  rw [rewrites_elemAt _ _ _ r k hk, xorChunk_elem _ _ _ (by omega)]
  rfl

/-! ## Multiplication -/

/-- The lookups that production writes out in its loops are the model's `mul16`. -/
theorem lookups_eq {β : Type} (lut : Lut) (lo hi : Std.U8) (k : Std.U16 → RustM β) :
    ((do
      massert (0#usize < 4#usize)
      let i1 ← lift (lo &&& 15#u8)
      let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
      let a ← Array.index_usize lut 0#usize
      let i3 ← Array.index_usize a i2
      massert (1#usize < 4#usize)
      let i4 ← lo >>> 4#i32
      let i5 ← lift (core.convert.num.FromUsizeU8.from i4)
      let a1 ← Array.index_usize lut 1#usize
      let i6 ← Array.index_usize a1 i5
      let i7 ← lift (i3 ^^^ i6)
      massert (2#usize < 4#usize)
      let i8 ← lift (hi &&& 15#u8)
      let i9 ← lift (core.convert.num.FromUsizeU8.from i8)
      let a2 ← Array.index_usize lut 2#usize
      let i10 ← Array.index_usize a2 i9
      let i11 ← lift (i7 ^^^ i10)
      massert (3#usize < 4#usize)
      let i12 ← hi >>> 4#i32
      let i13 ← lift (core.convert.num.FromUsizeU8.from i12)
      let a3 ← Array.index_usize lut 3#usize
      let i14 ← Array.index_usize a3 i13
      let prod ← lift (i11 ^^^ i14)
      k prod) : RustM β) =
      ((do let p ← lawful.environment.model.tables.mul16 lut lo hi; k p) : RustM β) := by
  have c : ∀ x : Std.U8, core.convert.num.FromUsizeU8.from x = UScalar.cast .Usize x :=
    fun _ => rfl
  have m : ∀ i : Std.Usize, i.val < 4 → massert (i < 4#usize) = .ok () := fun i h => by
    unfold massert
    rw [ite_eq_left (by scalar_tac)]
  unfold lawful.environment.model.tables.mul16
  simp only [m _ (show (0#usize).val < 4 by decide), m _ (show (1#usize).val < 4 by decide),
    m _ (show (2#usize).val < 4 by decide), m _ (show (3#usize).val < 4 by decide), c, lift,
    Std.bind_ok, Std.bind_assoc]

theorem set_get (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (j : Nat)
    (hi : i.val < s.val.length) : (s.set i x).val[j]! = if j = i.val then x else s.val[j]! := by
  rw [Slice.set_val_eq]
  by_cases h : j = i.val
  · subst h; simp [hi]
  · simp [h]

/-- The bytes that production writes for a product. -/
theorem split_ok (p : Std.U16) : ∃ q : Std.U16, (p >>> 8#i32 : RustM Std.U16) = .ok q ∧
    pair (UScalar.cast .U8 p) (UScalar.cast .U8 q) = p := by
  have h : (p >>> 8#i32 : RustM Std.U16) ⦃ q => q.val = p.val >>> 8 ⦄ := by
    step as ⟨q, hq⟩
    exact hq
  obtain ⟨q, h1, h2⟩ := exists_of_spec h
  obtain ⟨e1, e2⟩ := chunk.split_bytes p _ _ q rfl h2 rfl
  exact ⟨q, h1, pair_split _ _ _ e1 e2⟩

theorem slice_index_ok {T : Type} [Inhabited T] (s : Slice T) (i : Std.Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = .ok s.val[i.val]! := by
  apply ok_of_spec
  apply WP.spec_mono (Slice.index_usize_spec s i h)
  intro x hx
  rw [hx, getElem!_pos s.val i.val h]

theorem slice_update_ok {T : Type} (s : Slice T) (i : Std.Usize) (x : T)
    (h : i.val < s.val.length) : Slice.update s i x = .ok (s.set i x) :=
  ok_of_spec (Slice.update_spec s i x h)

theorem mul16_ok (t : ExpLog) (ht : TableSpec t.exp t.log) (lut : Lut) (l : Std.U16)
    (h : LutSpec lut l.val) (lo hi : Std.U8) :
    lawful.environment.model.tables.mul16 lut lo hi = .ok (mulU t (pair lo hi) l) := by
  apply ok_of_spec
  apply WP.spec_mono (mul16.spec lut lo hi l.val h)
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr, mulU_val ht, pair_val]

theorem mul_loop0_loop0.spec (n : Nat) (tb : Slice Std.U8 → Chunk)
    (sb : Slice Std.U8 × Slice Std.U8 → Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
    (t : ExpLog) (ht : TableSpec t.exp t.log) (lut : Lut) (l : Std.U16)
    (hlut : LutSpec lut l.val) (lo hi : Slice Std.U8)
    (hn : 32 - iter.start.val = n) (he : iter.end.val = 32) (h1 : lo.val.length = 32)
    (h2 : hi.val.length = 32) :
    ∃ lo' hi',
      engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0
        tb sb iter lut lo hi = .ok (tb (sb (lo', hi'))) ∧
        lo'.val.length = 32 ∧ hi'.val.length = 32 ∧ ∀ j < 32,
          pair lo'.val[j]! hi'.val[j]! =
            if iter.start.val ≤ j then mulU t (pair lo.val[j]! hi.val[j]!) l
            else pair lo.val[j]! hi.val[j]! := by
  induction n generalizing iter lo hi with
  | zero =>
    unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0
    rw [range_next_none iter (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨lo, hi, rfl, h1, h2, fun j hj => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0_loop0
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    rw [hnext]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [slice_index_ok lo _ (by omega), slice_index_ok hi _ (by omega)]
    simp only [Std.bind_ok]
    rw [lookups_eq, mul16_ok t ht lut l hlut]
    simp only [Std.bind_ok, lift]
    generalize hp : mulU t (pair lo.val[iter.start.val]! hi.val[iter.start.val]!) l = p
    obtain ⟨q, hq, hpq⟩ := split_ok p
    rw [slice_update_ok lo _ _ (by omega)]
    simp only [Std.bind_ok]
    rw [hq]
    simp only [Std.bind_ok]
    rw [slice_update_ok hi _ _ (by omega)]
    simp only [Std.bind_ok]
    obtain ⟨lo', hi', e, l1, l2, hv⟩ := ih { start := s, «end» := iter.end }
      (lo.set iter.start (UScalar.cast .U8 p)) (hi.set iter.start (UScalar.cast .U8 q))
      (by dsimp only; omega) he (by simpa using h1) (by simpa using h2)
    refine ⟨lo', hi', e, l1, l2, fun j hj => ?_⟩
    rw [hv j hj, set_get _ _ _ _ (by omega), set_get _ _ _ _ (by omega)]
    dsimp only
    by_cases hj' : j = iter.start.val
    · subst hj'
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (Nat.le_refl _),
        hpq, hp]
    · rw [ite_eq_right hj', ite_eq_right hj']
      by_cases h3 : s.val ≤ j
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]

theorem mul_add_loop0_loop0.spec (n : Nat) (tb : Slice Std.U8 → Chunk)
    (sb : Slice Std.U8 × Slice Std.U8 → Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
    (t : ExpLog) (ht : TableSpec t.exp t.log) (lut : Lut) (l : Std.U16)
    (hlut : LutSpec lut l.val) (lo hi ylo yhi : Slice Std.U8)
    (hn : 32 - iter.start.val = n) (he : iter.end.val = 32) (h1 : lo.val.length = 32)
    (h2 : hi.val.length = 32) (h3 : ylo.val.length = 32) (h4 : yhi.val.length = 32) :
    ∃ lo' hi', engine.engine_scalar.Scalar.mul_add_loop0_loop0
        tb sb iter lut lo hi ylo yhi = .ok (tb (sb (lo', hi'))) ∧
        lo'.val.length = 32 ∧ hi'.val.length = 32 ∧ ∀ j < 32,
          pair lo'.val[j]! hi'.val[j]! =
            if iter.start.val ≤ j then
              pair lo.val[j]! hi.val[j]! ^^^ mulU t (pair ylo.val[j]! yhi.val[j]!) l
            else pair lo.val[j]! hi.val[j]! := by
  induction n generalizing iter lo hi with
  | zero =>
    unfold engine.engine_scalar.Scalar.mul_add_loop0_loop0
    rw [range_next_none iter (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨lo, hi, rfl, h1, h2, fun j hj => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    unfold engine.engine_scalar.Scalar.mul_add_loop0_loop0
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    rw [hnext]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [slice_index_ok ylo _ (by omega), slice_index_ok yhi _ (by omega)]
    simp only [Std.bind_ok]
    rw [lookups_eq, mul16_ok t ht lut l hlut]
    simp only [Std.bind_ok, lift]
    generalize hp : mulU t (pair ylo.val[iter.start.val]! yhi.val[iter.start.val]!) l = p
    obtain ⟨q, hq, hpq⟩ := split_ok p
    rw [slice_index_ok lo _ (by omega)]
    simp only [Std.bind_ok]
    rw [slice_update_ok lo _ _ (by omega)]
    simp only [Std.bind_ok]
    rw [hq]
    simp only [Std.bind_ok]
    rw [slice_index_ok hi _ (by omega)]
    simp only [Std.bind_ok]
    rw [slice_update_ok hi _ _ (by omega)]
    simp only [Std.bind_ok]
    obtain ⟨lo', hi', e, l1, l2, hv⟩ := ih { start := s, «end» := iter.end }
      (lo.set iter.start (lo.val[iter.start.val]! ^^^ UScalar.cast .U8 p))
      (hi.set iter.start (hi.val[iter.start.val]! ^^^ UScalar.cast .U8 q))
      (by dsimp only; omega) he (by simpa using h1) (by simpa using h2)
    refine ⟨lo', hi', e, l1, l2, fun j hj => ?_⟩
    rw [hv j hj, set_get _ _ _ _ (by omega), set_get _ _ _ _ (by omega)]
    dsimp only
    by_cases hj' : j = iter.start.val
    · subst hj'
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (Nat.le_refl _),
        pair_xor, hpq, hp]
    · rw [ite_eq_right hj', ite_eq_right hj']
      by_cases h3 : s.val ≤ j
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-- The halves of a chunk, and the chunk of two halves. -/
theorem halves_ok (c : Chunk) (i : Std.Usize) (hi : i.val = 32) :
    ∃ lo hi' back, core.slice.Slice.split_at_mut (Array.to_slice c) i = .ok ((lo, hi'), back) ∧
      lo.val.length = 32 ∧ hi'.val.length = 32 ∧
      (∀ j < 32, pair lo.val[j]! hi'.val[j]! = elemU c j) ∧
      ∀ a b : Slice Std.U8, a.val.length = 32 → b.val.length = 32 → ∀ j < 32,
        elemU (Array.from_slice c (back (a, b))) j = pair a.val[j]! b.val[j]! := by
  have lc : c.val.length = 64 := by simp
  have ls : (Array.to_slice c).val.length = 64 := by rw [chunk_slice_val, lc]
  obtain ⟨⟨⟨lo, hi'⟩, back⟩, e, h⟩ := exists_of_spec
    (core.slice.Slice.split_at_mut.spec (Array.to_slice c) i (by
      show i.val ≤ (Array.to_slice c).val.length; omega))
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4
  have h1' : lo.val.length = 32 := by rw [← hi]; exact h1
  have h2' : hi'.val.length = 32 := by
    have : hi'.val.length = (Array.to_slice c).val.length - i.val := h2
    omega
  refine ⟨lo, hi', back, e, h1', h2', fun j hj => ?_, fun a b ha hb j hj => ?_⟩
  · rw [elemU_eq, h3, h4, chunk_slice_val, hi,
      getElem!_pos (c.val.take 32) j (by rw [List.length_take]; omega),
      getElem!_pos (c.val.drop 32) j (by rw [List.length_drop]; omega), List.getElem_take,
      List.getElem_drop, getElem!_pos c.val j (by omega), getElem!_pos c.val (j + 32) (by omega)]
    simp only [Nat.add_comm]
  · obtain ⟨h6, h7⟩ := h5 a b (by rw [hi]; exact ha) (by
      show b.val.length = (Array.to_slice c).val.length - i.val
      omega)
    have hl : (back (a, b)).val.length = 64 := by rw [h6, List.length_append]; omega
    rw [elemU_eq, Array.from_slice_val _ _ hl, h6,
      getElem!_pos (a.val ++ b.val) j (by rw [List.length_append]; omega),
      getElem!_pos (a.val ++ b.val) (j + 32) (by rw [List.length_append]; omega),
      List.getElem_append_left (by omega), List.getElem_append_right (by omega),
      getElem!_pos a.val j (by omega), getElem!_pos b.val j (by omega)]
    simp only [ha, Nat.add_sub_cancel]

/-- The chunk with the elements `f 0`, ..., `f 31`. -/
def ofElems (f : Nat → Std.U16) : Chunk :=
  .from ((List.range 64).map fun j =>
    if j < 32 then (⟨(f j).bv.extractLsb' 0 8⟩ : Std.U8)
    else (⟨(f (j - 32)).bv.extractLsb' 8 8⟩ : Std.U8)) (by simp)

theorem ofElems_elem (f : Nat → Std.U16) (j : Nat) (hj : j < 32) : elemU (ofElems f) j = f j := by
  rw [elemU_eq]
  unfold ofElems
  rw [Array.from_val, getElem!_pos _ j (by simp; omega), getElem!_pos _ (j + 32) (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
  rw [ite_eq_left hj, ite_eq_right (by omega)]
  apply UScalar.eq_of_val_eq
  exact congrArg BitVec.toNat (BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 8) (x := (f j).bv))

theorem eq_ofElems (c : Chunk) (f : Nat → Std.U16) (h : ∀ j < 32, elemU c j = f j) :
    c = ofElems f :=
  chunk_ext _ _ fun j hj => by rw [h j hj, ofElems_elem _ _ hj]

theorem half_ok : ∃ i : Std.Usize,
    (engine.SHARD_CHUNK_BYTES / 2#usize : RustM Std.Usize) = .ok i ∧ i.val = 32 := by
  apply exists_of_spec
  simp only [engine.SHARD_CHUNK_BYTES]
  step as ⟨i, hi⟩
  exact hi

theorem mul_loop0.spec (n : Nat) (a : core.slice.iter.IterMut Chunk)
    (back : core.slice.iter.IterMut Chunk → core.slice.iter.IterMut Chunk)
    (t : ExpLog) (ht : TableSpec t.exp t.log) (lut : Lut) (l : Std.U16)
    (hlut : LutSpec lut l.val) (hn : a.slice.val.length - a.i = n) :
    ∃ im,
      engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0
        a back lut = .ok (back im) ∧
      Rewrites (fun c => ofElems fun j => mulU t (elemU a.slice.val[c]! j) l) a.i a.slice
        im.slice := by
  induction n generalizing a back with
  | zero =>
    unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0
    rw [next_mut_none a (by omega)]
    exact ⟨a, by simp, Rewrites.done _ _ _ (by omega)⟩
  | succ n ih =>
    unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul_loop0
    rw [next_mut_some a (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    obtain ⟨i, hi, hi32⟩ := half_ok
    rw [hi]
    simp only [Std.bind_ok]
    obtain ⟨lo, hi', bk, e, l1, l2, hp, hb⟩ := halves_ok a.slice.val[a.i]! i hi32
    rw [e]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨lo1, hi1, e1, l3, l4, hv⟩ := mul_loop0_loop0.spec 32
      (Array.from_slice a.slice.val[a.i]!) bk { start := 0#usize, «end» := i } t ht lut l hlut
      lo hi' rfl hi32 l1 l2
    rw [e1]
    simp only [Std.bind_ok]
    rw [eq_ofElems (Array.from_slice a.slice.val[a.i]! (bk (lo1, hi1)))
      (fun j => mulU t (elemU a.slice.val[a.i]! j) l) (fun j hj => by
        rw [hb _ _ l3 l4 j hj, (hv j hj).trans (ite_eq_left (Nat.zero_le j)), hp j hj])]
    obtain ⟨im, h1, h2⟩ := ih { a with i := a.i + 1 } _ (by dsimp only; omega)
    rw [h1]
    exact ⟨_, rfl, Rewrites.step _ _ _ _ (show a.i < a.slice.val.length by omega) h2⟩

theorem mul_add_loop0.spec (n : Nat) (a : core.slice.iter.IterMut Chunk)
    (back : core.slice.iter.IterMut Chunk → core.slice.iter.IterMut Chunk)
    (b : core.slice.iter.Iter Chunk)
    (t : ExpLog) (ht : TableSpec t.exp t.log) (lut : Lut) (l : Std.U16)
    (hlut : LutSpec lut l.val) (hn : a.slice.val.length - a.i = n)
    (hl : a.slice.val.length = b.slice.val.length) (hi : a.i = b.i) :
    ∃ im, engine.engine_scalar.Scalar.mul_add_loop0 a back lut b = .ok (back im) ∧
      Rewrites (fun c => ofElems fun j =>
        elemU a.slice.val[c]! j ^^^ mulU t (elemU b.slice.val[c]! j) l) a.i a.slice
        im.slice := by
  induction n generalizing a back b with
  | zero =>
    unfold engine.engine_scalar.Scalar.mul_add_loop0
    rw [next_mut_none a (by omega)]
    exact ⟨a, by simp, Rewrites.done _ _ _ (by omega)⟩
  | succ n ih =>
    unfold engine.engine_scalar.Scalar.mul_add_loop0
    rw [next_mut_some a (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_some b (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, lift, Array.to_slice_mut]
    obtain ⟨i, hi0, hi32⟩ := half_ok
    rw [hi0]
    simp only [Std.bind_ok]
    obtain ⟨lo, hi', bk, e, l1, l2, hp, hb⟩ := halves_ok a.slice.val[a.i]! i hi32
    rw [e]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨ylo, yhi, e0, l5, l6, hy⟩ : ∃ ylo yhi,
        core.slice.Slice.split_at (Array.to_slice b.slice.val[b.i]!) i = .ok (ylo, yhi) ∧
        ylo.val.length = 32 ∧ yhi.val.length = 32 ∧
        ∀ j < 32, pair ylo.val[j]! yhi.val[j]! = elemU b.slice.val[b.i]! j := by
      obtain ⟨ylo, yhi, bk', e', q1, q2, q3, -⟩ := halves_ok b.slice.val[b.i]! i hi32
      refine ⟨ylo, yhi, ?_, q1, q2, q3⟩
      unfold core.slice.Slice.split_at_mut at e'
      unfold core.slice.Slice.split_at
      split at e'
      · rename_i hc
        rw [dite_eq_left hc]
        simp only [Result.ok.injEq, Prod.mk.injEq] at e' ⊢
        exact e'.1
      · simp at e'
    rw [e0]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨lo1, hi1, e1, l3, l4, hv⟩ := mul_add_loop0_loop0.spec 32
      (Array.from_slice a.slice.val[a.i]!) bk { start := 0#usize, «end» := i } t ht lut l hlut
      lo hi' ylo yhi rfl hi32 l1 l2 l5 l6
    rw [e1]
    simp only [Std.bind_ok]
    rw [eq_ofElems (Array.from_slice a.slice.val[a.i]! (bk (lo1, hi1)))
      (fun j => elemU a.slice.val[a.i]! j ^^^ mulU t (elemU b.slice.val[b.i]! j) l) (fun j hj => by
        rw [hb _ _ l3 l4 j hj, (hv j hj).trans (ite_eq_left (Nat.zero_le j)), hp j hj, hy j hj])]
    obtain ⟨im, h1, h2⟩ := ih { a with i := a.i + 1 } _ { b with i := b.i + 1 }
      (by dsimp only; omega) hl (by dsimp only; omega)
    rw [h1]
    refine ⟨_, rfl, ?_⟩
    have := Rewrites.step _ _ _ _ (show a.i < a.slice.val.length by omega) h2
    rw [← hi]
    exact this

/-- The lookup of the nibble tables. -/
theorem lut_ok (e : Eng) (l : Std.U16) :
    Array.index_usize e.mul16 (UScalar.cast .Usize l) = .ok e.mul16.val[l.val]! := by
  have hl : (UScalar.cast .Usize l : Std.Usize).val = l.val := U16.cast_Usize_val_eq l
  have hlt := u16_lt l
  have hlen : e.mul16.val.length = 65536 := by simp
  apply ok_of_spec
  apply WP.spec_mono (Array.index_usize_spec e.mul16 (UScalar.cast .Usize l)
    (by show _ < e.mul16.val.length; omega))
  intro x hx
  rw [hx, ← getElem!_pos e.mul16.val, hl]

/-- `Scalar::mul_add` adds the product element by element, for slices of the same length. -/
theorem mul_add.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (xs ys : Slice Chunk)
    (l : Std.U16) (h : xs.val.length = ys.val.length) :
    engine.engine_scalar.Scalar.mul_add e xs ys l ⦃ r => r.val.length = xs.val.length ∧
      ∀ k < 32 * xs.val.length,
        elemAt r.val k = elemAt xs.val k ^^^ mulU t (elemAt ys.val k) l ⦄ := by
  unfold engine.engine_scalar.Scalar.mul_add
  simp only [lift, Std.bind_ok, lut_ok, core.slice.Slice.iter_mut, core.slice.Slice.iter,
    uncurry_apply_pair]
  obtain ⟨im, e1, r⟩ := mul_add_loop0.spec _ { slice := xs } (fun im => im) { slice := ys, i := 0 }
    t he.tableSpec _ l (he.lut l) rfl h rfl
  rw [e1]
  simp only [Std.bind_ok, WP.spec_ok]
  refine ⟨r.1, fun k hk => ?_⟩
  rw [rewrites_elemAt _ _ _ r k hk, ofElems_elem _ _ (by omega)]
  rfl

/-- `Scalar::mul` multiplies element by element. -/
theorem mul.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (xs : Slice Chunk) (l : Std.U16) :
    SInst.mul e xs l ⦃ r => r.val.length = xs.val.length ∧
      ∀ k < 32 * xs.val.length, elemAt r.val k = mulU t (elemAt xs.val k) l ⦄ := by
  show engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul
    e xs l ⦃ _ ⦄
  unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.mul
  simp only [lift, Std.bind_ok, lut_ok, core.slice.Slice.iter_mut, uncurry_apply_pair]
  obtain ⟨im, e1, r⟩ := mul_loop0.spec _ { slice := xs } (fun im => im)
    t he.tableSpec _ l (he.lut l) rfl
  rw [e1]
  simp only [Std.bind_ok, WP.spec_ok]
  refine ⟨r.1, fun k hk => ?_⟩
  rw [rewrites_elemAt _ _ _ r k hk, ofElems_elem _ _ (by omega)]
  rfl

/-! ## Zero -/

theorem clone_zeroChunk : CloneChunk.clone zeroChunk ⦃ c => c = zeroChunk ⦄ :=
  Array.clone_spec (fun _ _ => rfl)

/-- Filling with the zero chunk. -/
theorem fill_zero_val (xs : Slice Chunk) :
    core.slice.Slice.fill CloneChunk xs zeroChunk ⦃ r =>
      r.val = List.replicate xs.val.length zeroChunk ⦄ := by
  apply WP.spec_mono (core.slice.Slice.fill.spec CloneChunk xs zeroChunk clone_zeroChunk)
  intro r hr
  exact hr.2

/-- Filling a shard with the zero chunk. -/
theorem fill_zero.lanes (xs : Slice Chunk) :
    core.slice.Slice.fill CloneChunk xs zeroChunk ⦃ r => r.val.length = xs.val.length ∧
      ∀ k < 32 * xs.val.length, elemAt r.val k = 0#u16 ⦄ := by
  apply WP.spec_mono (fill_zero_val xs)
  intro r hr
  refine ⟨by rw [hr, List.length_replicate], fun k hk => ?_⟩
  unfold elemAt
  rw [hr, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate,
    elemU_zero _ (by omega)]

end
end
end commonware_cryptography.reed_solomon.production
