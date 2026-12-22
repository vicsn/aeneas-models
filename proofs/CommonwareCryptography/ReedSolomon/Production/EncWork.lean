module
public import CommonwareCryptography.ReedSolomon.Production.EncCounts

/-! # The work buffer of the encoders

`EncoderWork` takes the bytes of the originals into lanes and gives the bytes of the recovery shards
back. Both encoders run on it. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

abbrev EWork := rate.encoder_work.EncoderWork

/-- Production's `AsRef<[u8]>` of `&[u8]`. -/
abbrev RefInst := Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)

/-- The work buffer is set up for `O` originals and `R` recovery shards of `B` bytes, with `n`
shards of `w` chunks. -/
structure WorkOk (x : EWork) (O R B n w : Std.Usize) : Prop where
  original : x.original_count = O
  recovery : x.recovery_count = R
  bytes : x.shard_bytes = B
  count : x.shards.shard_count = n
  chunks : x.shards.shard_chunk_count = w
  wf : WF (sview x.shards)

/-- The first `m` shards hold the originals `os`, the others are zero. -/
def Held (x : EWork) (os : Nat → List Std.U8) (B n w m : Nat) : Prop :=
  (∀ j < m, ∀ k < B / 2, laneV (sview x.shards) k j = byteElem (os j) k) ∧
    ∀ j, m ≤ j → j < n → ∀ k < 32 * w, laneV (sview x.shards) k j = 0#u16

/-- `EncoderWork::reset` on a new work buffer. -/
theorem reset_new_work_ok (O R B n w : Std.Usize) (os : Nat → List Std.U8)
    (h : Fits n.val B.val w.val) :
    ∃ x0 x : EWork, rate.encoder_work.EncoderWork.new = .ok x0 ∧
      rate.encoder_work.EncoderWork.reset x0 O R B n = .ok x ∧ WorkOk x O R B n w ∧
      x.original_received_count = 0#usize ∧ Held x os B.val n.val w.val 0 := by
  have hb := h.bound
  obtain ⟨s0, s, e0, e1, h1, h2, h3, h4⟩ := resize_new_ok n w (by omega)
  unfold rate.encoder_work.EncoderWork.new
  simp only [e0, Std.bind_ok]
  refine ⟨_, (⟨O, R, B, 0#usize, s⟩ : EWork), rfl, ?_, ⟨rfl, rfl, rfl, h1, h2, h3⟩, rfl,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj k hk => h4 k hk j hj⟩
  unfold rate.encoder_work.EncoderWork.reset
  have hm : core.num.Usize.is_multiple_of B 2#usize = .ok true := by
    unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
    have : B.val % (2#usize : Std.Usize).val = 0 := h.even
    rw [this]
    rfl
  simp only [hm, massert_ok True trivial, engine.SHARD_CHUNK_BYTES, div_ceil_ok _ B w h, e1, Std.bind_ok]

/-- `EncoderWork::add_original_shard` of a shard of `B` bytes. -/
theorem add_shard_ok (x : EWork) (O R B n w : Std.Usize) (os : Nat → List Std.U8)
    (s : Slice Std.U8) (h : WorkOk x O R B n w) (hf : Fits n.val B.val w.val)
    (hr : x.original_received_count.val < O.val) (hO : O.val ≤ n.val)
    (hh : Held x os B.val n.val w.val x.original_received_count.val)
    (hs : s.val = os x.original_received_count.val) (hB : s.val.length = B.val) :
    ∃ x' : EWork, rate.encoder_work.EncoderWork.add_original_shard RefInst x s =
        .ok (core.result.Result.Ok (), x') ∧ WorkOk x' O R B n w ∧
      x'.original_received_count.val = x.original_received_count.val + 1 ∧
      Held x' os B.val n.val w.val (x.original_received_count.val + 1) := by
  have hb := hf.bound
  have hle := hf.le
  have hw : 64 * w.val ≤ Usize.max := by
    have := Nat.le_mul_of_pos_left w.val (show 0 < n.val by omega)
    omega
  have hin : x.original_received_count.val < x.shards.shard_count.val := by rw [h.count]; omega
  obtain ⟨s', e1, u, g1, g2⟩ := insert.lanes x.shards x.original_received_count s h.wf hin
    (by rw [hB]; exact hf.even) (by rw [hB, h.chunks]; exact hle) (by rw [h.chunks]; exact hw)
  obtain ⟨c, e2, hc⟩ := add_ok x.original_received_count 1#usize (by scalar_tac)
  have hc' : c.val = x.original_received_count.val + 1 := hc
  have hsl : Slice.len s = x.shard_bytes := UScalar.eq_of_val_eq (by rw [h.bytes, ← hB]; simp)
  have hl : lanes (sview x.shards) = 32 * w.val := by
    show 32 * x.shards.shard_chunk_count.val = _
    rw [h.chunks]
  refine ⟨{ x with original_received_count := c, shards := s' }, ?_,
    ⟨h.original, h.recovery, h.bytes, u.1.trans h.count, u.2.1.trans h.chunks, u.wf h.wf⟩, hc', ?_, ?_⟩
  · unfold rate.encoder_work.EncoderWork.add_original_shard
    have ea : Shared0T.Insts.CoreConvertAsRef.as_ref (Slice.Insts.CoreConvertAsRefSlice Std.U8) s =
      .ok s := rfl
    simp only [ea, Std.bind_ok]
    rw [ite_eq_right (fun h' => by rw [h', h.original] at hr; omega)]
    simp only [hsl, bne_self_eq_false, Bool.false_eq_true, ite_false, e1, e2, Std.bind_ok]
  · intro j hj k hk
    show laneV (sview s') k j = _
    have hkl : k < lanes (sview x.shards) := by rw [hl]; omega
    by_cases hji : j = x.original_received_count.val
    · subst hji
      rw [g2 k (by omega), hs]
    · rw [laneV_chunks _ _ _ (by rw [u.lanes]; exact hkl), g1 j (by rw [h.count]; omega) hji,
        ← laneV_chunks _ _ _ hkl]
      exact hh.1 j (by omega) k hk
  · intro j hj hjn k hk
    show laneV (sview s') k j = _
    have hkl : k < lanes (sview x.shards) := by rw [hl]; exact hk
    rw [laneV_chunks _ _ _ (by rw [u.lanes]; exact hkl), g1 j (by rw [h.count]; omega) (by omega),
      ← laneV_chunks _ _ _ hkl]
    exact hh.2 j (by omega) hjn k hk

/-- `EncoderWork::add_original_shard` of a shard of another size is an error. -/
theorem add_shard_err (x : EWork) (s : Slice Std.U8)
    (hr : x.original_received_count.val < x.original_count.val)
    (hB : s.val.length ≠ x.shard_bytes.val) :
    ∃ e, rate.encoder_work.EncoderWork.add_original_shard RefInst x s =
        .ok (core.result.Result.Err e, x) := by
  unfold rate.encoder_work.EncoderWork.add_original_shard
  have ea : Shared0T.Insts.CoreConvertAsRef.as_ref (Slice.Insts.CoreConvertAsRefSlice Std.U8) s =
      .ok s := rfl
  have hne : Slice.len s ≠ x.shard_bytes := fun h' => hB (by rw [← h']; simp)
  simp only [ea, Std.bind_ok]
  rw [ite_eq_right (fun h' => by rw [h'] at hr; omega)]
  simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true]
  exact ⟨_, rfl⟩

/-- `EncoderWork::encode_begin` when every original is there. -/
theorem encode_begin_ok (x : EWork) (O R B n w : Std.Usize) (h : WorkOk x O R B n w)
    (hr : x.original_received_count = x.original_count) :
    ∃ back, rate.encoder_work.EncoderWork.encode_begin x =
        .ok (core.result.Result.Ok (sview x.shards, O, R), back) ∧
      ∀ v : View, Upd (sview x.shards) v →
        back (core.result.Result.Ok ({ sview x.shards with data := v.data }, O, R)) =
          { x with shards := { x.shards with data := { slice := v.data } } } := by
  obtain ⟨bk, e, hb⟩ := as_ref_mut_ok x.shards h.wf
  unfold rate.encoder_work.EncoderWork.encode_begin
  rw [ite_eq_left hr, e]
  simp only [Std.bind_ok, uncurry_apply_pair, h.original, h.recovery]
  refine ⟨_, rfl, fun v hu => ?_⟩
  dsimp only
  rw [hb _ (by exact hu.2.2)]

/-- `EncoderWork::undo_last_chunk_encoding` on the view `v` that an encode left. -/
theorem undo_work_ok (x : EWork) (O R B n w : Std.Usize) (h : WorkOk x O R B n w)
    (hf : Fits n.val B.val w.val) (hR : R.val ≤ n.val) (v : View) (hu : Upd (sview x.shards) v) :
    ∃ x' : EWork, rate.encoder_work.EncoderWork.undo_last_chunk_encoding
        { x with shards := { x.shards with data := { slice := v.data } } } = .ok x' ∧
      WorkOk x' O R B n w ∧ ∀ i < R.val, ∀ k < B.val / 2,
        byteElem (shardBytes (sview x'.shards) i B.val) k = laneV v k i := by
  have hv : sview { x.shards with data := { slice := v.data } } = v := hu.eq
  obtain ⟨s', e, u, _, g⟩ := undo.lanes { x.shards with data := { slice := v.data } } B 0#usize R
    (by rw [hv]; exact hu.wf h.wf) (by show R.val ≤ x.shards.shard_count.val; rw [h.count]; exact hR)
    hf.even (by show _ ≤ 64 * x.shards.shard_chunk_count.val; rw [h.chunks]; exact hf.le)
  rw [hv] at u g
  have u' := hu.trans u
  refine ⟨{ x with shards := s' }, ?_, ⟨h.original, h.recovery, h.bytes, u'.1.trans h.count,
    u'.2.1.trans h.chunks, u'.wf h.wf⟩, fun i hi k hk => g i (Nat.zero_le _) hi k hk⟩
  unfold rate.encoder_work.EncoderWork.undo_last_chunk_encoding
  simp only [h.bytes, h.recovery, e, Std.bind_ok]

/-! ## Reading the recovery shards -/

theorem recovery_shard_ok (x : EWork) (O R B n w i : Std.Usize) (h : WorkOk x O R B n w)
    (hf : Fits n.val B.val w.val) (hR : R.val ≤ n.val) (hi : i.val < R.val) :
    ∃ r : alloc.vec.Vec Std.U8,
      formal.environment.codec.recovery_shard { work := x } i = .ok (some r) ∧
      r.val = shardBytes (sview x.shards) i.val B.val := by
  have hb := hf.bound
  have hle := hf.le
  have hw : 64 * w.val ≤ Usize.max := by
    have := Nat.le_mul_of_pos_left w.val (show 0 < n.val by omega)
    omega
  obtain ⟨d, f, r, e1, e2, e3, hr⟩ := shard_prefix_ok x.shards i B h.wf (by rw [h.count]; omega)
    (by rw [h.chunks]; exact hle) (by rw [h.chunks]; exact hw)
  obtain ⟨r', e4, hr'⟩ := exists_of_spec
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 r (fun _ _ => rfl))
  refine ⟨r', ?_, by rw [← hr, hr']; rfl⟩
  unfold formal.environment.codec.recovery_shard encoder_result.EncoderResult.recovery
    rate.encoder_work.EncoderWork.recovery
  rw [ite_eq_left (by rw [h.recovery]; exact hi)]
  simp only [e1, e2, h.bytes, e3, e4, Std.bind_ok]

theorem recovery_shards_loop_ok (m : Nat) (x : EWork) (O R B n w i : Std.Usize)
    (h : WorkOk x O R B n w) (hf : Fits n.val B.val w.val) (hR : R.val ≤ n.val)
    (rec : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hm : m = R.val - i.val) (hi : i.val ≤ R.val)
    (hl : rec.val.length = i.val)
    (hd : ∀ j < i.val, (rec.val[j]!).val = shardBytes (sview x.shards) j B.val) :
    ∃ r, formal.environment.codec.recovery_shards_loop x R rec i = .ok r ∧
      r.val.length = R.val ∧
      ∀ j < R.val, (r.val[j]!).val = shardBytes (sview x.shards) j B.val := by
  induction m generalizing rec i with
  | zero =>
    unfold formal.environment.codec.recovery_shards_loop
    rw [ite_eq_right (by scalar_tac)]
    have : i.val = R.val := by omega
    rw [this] at hl hd
    exact ⟨rec, rfl, hl, hd⟩
  | succ m ih =>
    unfold formal.environment.codec.recovery_shards_loop
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨s, e1, hs⟩ := recovery_shard_ok x O R B n w i h hf hR (by omega)
    obtain ⟨rec', e2, hr⟩ := exists_of_spec
      (alloc.vec.Vec.push_spec rec s (by have := R.hBounds; scalar_tac))
    obtain ⟨i', e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i'.val = i.val + 1 := hi'
    simp only [e1, e2, e3, Std.bind_ok]
    apply ih i' rec' (by omega) (by omega) (by rw [hr, List.length_append, hl, hi1]; rfl)
    intro j hj
    rw [hr, get_append, hl]
    by_cases hj' : j < i.val
    · rw [ite_eq_left hj', hd j hj']
    · rw [ite_eq_right hj', show j = i.val by omega, Nat.sub_self]
      exact hs

/-- `codec::recovery_shards` copies every recovery shard. -/
theorem recovery_shards_ok (x : EWork) (O R B n w : Std.Usize)
    (h : WorkOk x O R B n w) (hf : Fits n.val B.val w.val) (hR : R.val ≤ n.val) :
    ∃ r back, formal.environment.codec.recovery_shards { work := x } R =
        .ok (some r, { work := x }, back) ∧ r.val.length = R.val ∧
      ∀ j < R.val, (r.val[j]!).val = shardBytes (sview x.shards) j B.val := by
  obtain ⟨r, e, h1, h2⟩ := recovery_shards_loop_ok _ x O R B n w 0#usize h hf hR
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) rfl (Nat.zero_le _) rfl
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  unfold formal.environment.codec.recovery_shards
  simp only [e, Std.bind_ok]
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using h1))]
  exact ⟨r, _, rfl, h1, h2⟩

theorem drop_glue_ok (r : encoder_result.EncoderResult) :
    ∃ y, encoder_result.EncoderResult.drop_glue r = .ok y := by
  unfold encoder_result.EncoderResult.drop_glue
    encoder_result.EncoderResult.Insts.CoreOpsDropDrop.drop
    rate.encoder_work.EncoderWork.reset_received
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

/-! ## The claims' reading of the shards -/

/-- The bytes of original `j`. -/
def origs (originals : Slice (alloc.vec.Vec Std.U8)) (j : Nat) : List Std.U8 :=
  (originals.val[j]!).val

/-- `codec::all_of_size`. -/
theorem all_of_size_loop_ok (m : Nat) (s : Slice (alloc.vec.Vec Std.U8)) (B i : Std.Usize)
    (hm : m = s.val.length - i.val) :
    ∃ b, formal.environment.codec.all_of_size_loop s B i = .ok b ∧
      (b = true → ∀ j, i.val ≤ j → j < s.val.length → (origs s j).length = B.val) := by
  induction m generalizing i with
  | zero =>
    unfold formal.environment.codec.all_of_size_loop
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨true, rfl, fun _ j h1 h2 => by omega⟩
  | succ m ih =>
    unfold formal.environment.codec.all_of_size_loop
    dsimp only
    rw [ite_eq_left (by scalar_tac), slice_index_ok s i (by omega)]
    simp only [Std.bind_ok]
    split
    · exact ⟨false, rfl, fun h => by simp at h⟩
    · rename_i hne
      have hl : alloc.vec.Vec.len s.val[i.val]! = B := Decidable.byContradiction
        fun h => hne (bne_iff_ne.mpr h)
      have := s.property
      obtain ⟨i', e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
      have hi1 : i'.val = i.val + 1 := hi'
      obtain ⟨b, e, h⟩ := ih i' (by omega)
      simp only [e3, Std.bind_ok]
      refine ⟨b, e, fun hb j h1 h2 => ?_⟩
      by_cases hj : j = i.val
      · subst hj
        unfold origs
        rw [← hl]
        simp
      · exact h hb j (by omega) h2

/-- `codec::shard_elements`: element `k` of every original, then zeros. -/
theorem shard_elements_loop_ok (m : Nat) (s : Slice (alloc.vec.Vec Std.U8)) (B k n i : Std.Usize)
    (el : alloc.vec.Vec Std.U16) (hm : m = n.val - i.val) (hi : i.val ≤ n.val)
    (hB : ∀ j < s.val.length, (origs s j).length = B.val) (he : B.val % 2 = 0)
    (hk : k.val < B.val / 2) (hl : el.val.length = i.val)
    (hd : ∀ j < i.val, el.val[j]! =
      if j < s.val.length then byteElem (origs s j) k.val else 0#u16) :
    ∃ r, formal.environment.codec.shard_elements_loop s k n el i = .ok r ∧
      r.val.length = n.val ∧ ∀ j < n.val, r.val[j]! =
        if j < s.val.length then byteElem (origs s j) k.val else 0#u16 := by
  induction m generalizing i el with
  | zero =>
    unfold formal.environment.codec.shard_elements_loop
    rw [ite_eq_right (by scalar_tac)]
    have : i.val = n.val := by omega
    rw [this] at hl hd
    exact ⟨el, rfl, hl, hd⟩
  | succ m ih =>
    unfold formal.environment.codec.shard_elements_loop
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨i', e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i'.val = i.val + 1 := hi'
    obtain ⟨el', e2, hr⟩ := exists_of_spec
      (alloc.vec.Vec.push_spec el (if i.val < s.val.length then byteElem (origs s i.val) k.val
        else 0#u16) (by have := n.hBounds; scalar_tac))
    have key : (if i < Slice.len s then (do
          let v ← Slice.index_usize s i
          let s1 := alloc.vec.Vec.deref v
          let i2 ← formal.environment.codec.shard_element s1 k
          alloc.vec.Vec.push el i2)
        else alloc.vec.Vec.push el 0#u16 : RustM (alloc.vec.Vec Std.U16)) = .ok el' := by
      by_cases hlt : i.val < s.val.length
      · rw [ite_eq_left hlt] at e2
        have hv : (alloc.vec.Vec.deref s.val[i.val]!).val = origs s i.val := by
          unfold origs alloc.vec.Vec.deref
          rw [Slice.from_val]
        have hb : (alloc.vec.Vec.deref s.val[i.val]!).val.length = B.val := by
          rw [hv]
          exact hB i.val hlt
        rw [ite_eq_left (by scalar_tac), slice_index_ok s i hlt]
        simp only [Std.bind_ok]
        rw [shard_element_ok _ k (by rw [hb]; exact he) (by rw [hb]; exact hk), hv]
        simp only [Std.bind_ok]
        exact e2
      · rw [ite_eq_right hlt] at e2
        rw [ite_eq_right (by scalar_tac)]
        exact e2
    dsimp only at key ⊢
    rw [key]
    simp only [e3, Std.bind_ok]
    apply ih i' el' (by omega) (by omega) (by rw [hr, List.length_append, hl, hi1]; rfl)
    intro j hj
    rw [hr, get_append, hl]
    by_cases hj' : j < i.val
    · rw [ite_eq_left hj', hd j hj']
    · rw [ite_eq_right hj', show j = i.val by omega, Nat.sub_self]
      rfl

/-- A lane that holds the originals is the vector that the claims give to the model. -/
theorem Held.lane {x : EWork} {O R B n w : Std.Usize} {s : Slice (alloc.vec.Vec Std.U8)}
    (h : Held x (origs s) B.val n.val w.val s.val.length) (hw : WorkOk x O R B n w)
    (hf : Fits n.val B.val w.val) (k : Nat) (hk : k < B.val / 2) (el : alloc.vec.Vec Std.U16)
    (hl : el.val.length = n.val) (he : ∀ j < n.val, el.val[j]! =
        if j < s.val.length then byteElem (origs s j) k else 0#u16) :
    el = lane (sview x.shards) k := by
  have hle := hf.le
  have hc : (sview x.shards).shard_count = n := hw.count
  apply eq_lane _ _ _ (by rw [hl, hc])
  intro i hi
  rw [hc] at hi
  rw [he i hi]
  by_cases hlt : i < s.val.length
  · rw [ite_eq_left hlt]
    exact (h.1 i hlt k hk).symm
  · rw [ite_eq_right hlt]
    exact (h.2 i (by omega) hi k (by omega)).symm

end
end
end commonware_cryptography.reed_solomon.production
