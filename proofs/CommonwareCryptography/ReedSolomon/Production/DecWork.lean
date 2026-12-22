module
public import CommonwareCryptography.ReedSolomon.Production.DecBits
public import CommonwareCryptography.ReedSolomon.Production.EncWork

/-! # The work buffer of the decoders

What `DecoderWork` holds after some shards have been added (`Added`), what `decode_begin` lends,
and what the result returns for each original. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck Finset
@[expose] public section
noncomputable section

abbrev DWork := rate.decoder_work.DecoderWork

/-- Where a decoder keeps its shards: `O` originals from `ob` and `R` recovery shards from `rb`,
in `n` shards of `w` chunks, for shards of `B` bytes. -/
structure Place (O R B ob rb n w : Std.Usize) : Prop where
  fits : Fits n.val B.val w.val
  obn : ob.val + O.val ≤ n.val
  rbn : rb.val + R.val ≤ n.val
  disj : ob.val + O.val ≤ rb.val ∨ rb.val + R.val ≤ ob.val
  n65 : n.val ≤ 65536

/-- The configuration of a work buffer. -/
structure DOk (d : DWork) (O R B ob rb n w : Std.Usize) : Prop where
  original : d.original_count = O
  recovery : d.recovery_count = R
  bytes : d.shard_bytes = B
  obase : d.original_base_pos = ob
  rbase : d.recovery_base_pos = rb
  count : d.shards.shard_count = n
  chunks : d.shards.shard_chunk_count = w
  wf : WF (sview d.shards)
  lenO : ob.val + O.val ≤ d.received.bits.val.length
  lenR : rb.val + R.val ≤ d.received.bits.val.length

/-- The number of marks below `i`. -/
def marks (g : Nat → Bool) (i : Nat) : Nat := ((range i).filter (fun x => g x = true)).card

theorem marks_zero (g : Nat → Bool) : marks g 0 = 0 := rfl

theorem marks_succ (g : Nat → Bool) (i : Nat) :
    marks g (i + 1) = marks g i + if g i = true then 1 else 0 := by
  unfold marks
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem marks_le (g : Nat → Bool) (i : Nat) : marks g i ≤ i := by
  unfold marks
  exact le_trans (card_filter_le _ _) (by simp)

theorem marks_all (g : Nat → Bool) (i : Nat) (h : marks g i = i) (x : Nat) (hx : x < i) :
    g x = true := by
  unfold marks at h
  have h' : (range i).filter (fun x => g x = true) = range i := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [h]
    simp
  have := h' ▸ mem_range.mpr hx
  exact (mem_filter.mp this).2

theorem marks_add (g : Nat → Bool) (a b : Nat) :
    marks g (a + b) = marks g a + marks (fun x => g (a + x)) b := by
  induction b with
  | zero => simp [marks_zero]
  | succ b ih => rw [← Nat.add_assoc, marks_succ, ih, marks_succ]; omega

/-- The marked ones of the first `i` originals and of the first `j` recovery shards are in the
work buffer, and marked as received. -/
structure Added (d : DWork) (B ob rb : Nat) (os rs : Nat → List Std.U8)
    (gO gR : Nat → Bool) (i j : Nat) : Prop where
  bits : ∀ p, bit d.received p = true ↔ ((ob ≤ p ∧ p < ob + i ∧ gO (p - ob) = true) ∨
    (rb ≤ p ∧ p < rb + j ∧ gR (p - rb) = true))
  cO : d.original_received_count.val = marks gO i
  cR : d.recovery_received_count.val = marks gR j
  laneO : ∀ x < i, gO x = true → ∀ k < B / 2, laneV (sview d.shards) k (ob + x) = byteElem (os x) k
  laneR : ∀ x < j, gR x = true → ∀ k < B / 2, laneV (sview d.shards) k (rb + x) = byteElem (rs x) k

theorem max_ok (x y : Std.Usize) : ∃ z : Std.Usize, core.cmp.max core.cmp.OrdUsize x y = .ok z ∧
    x.val ≤ z.val ∧ y.val ≤ z.val := by
  refine ⟨core.cmp.impls.OrdUsize.max x y, rfl, ?_⟩
  rw [core.cmp.impls.OrdUsize.max_val]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- `DecoderWork::reset` on a new work buffer. -/
theorem dec_reset_ok (O R B ob rb n w : Std.Usize) (os rs : Nat → List Std.U8) (gO gR : Nat → Bool)
    (h : Place O R B ob rb n w) :
    ∃ x0 x : DWork, rate.decoder_work.DecoderWork.new = .ok x0 ∧
      rate.decoder_work.DecoderWork.reset x0 O R B ob rb n = .ok x ∧ DOk x O R B ob rb n w ∧
      Added x B.val ob.val rb.val os rs gO gR 0 0 := by
  have hb := h.fits.bound
  have := h.obn
  have := h.rbn
  have := h.n65
  obtain ⟨s0, s, e0, e1, h1, h2, h3, h4⟩ := resize_new_ok n w (by omega)
  obtain ⟨i, e2, hi⟩ := add_ok ob O (by scalar_tac)
  obtain ⟨i1, e3, hi1⟩ := add_ok rb R (by scalar_tac)
  obtain ⟨m, e4, hm1, hm2⟩ := max_ok i i1
  obtain ⟨b0, b1, b2, e5, e6, e7, hl, hz⟩ := bit_new_ok m
  have hm : core.num.Usize.is_multiple_of B 2#usize = .ok true := by
    unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
    have : B.val % (2#usize : Std.Usize).val = 0 := h.fits.even
    rw [this]
    rfl
  refine ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize, b0, s0⟩,
    ⟨O, R, B, ob, rb, 0#usize, 0#usize, b2, s⟩, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, by dsimp only; omega, by dsimp only; omega⟩,
    ⟨fun p => ?_, rfl, rfl, fun x hx => absurd hx (Nat.not_lt_zero x),
      fun x hx => absurd hx (Nat.not_lt_zero x)⟩⟩
  · unfold rate.decoder_work.DecoderWork.new
    simp only [e5, e0, Std.bind_ok]
  · unfold rate.decoder_work.DecoderWork.reset
    refine bind_eq hm ?_
    refine bind_eq (massert_ok True trivial) ?_
    refine bind_eq e2 ?_
    refine bind_eq e3 ?_
    refine bind_eq e4 ?_
    refine bind_eq e6 ?_
    have e7' := e7
    unfold fixedbitset.FixedBitSet.len at e7' ⊢
    simp only [engine.SHARD_CHUNK_BYTES]
    simp only [Std.bind_ok] at e7' ⊢
    refine bind_eq e7' ?_
    refine bind_eq (div_ceil_ok _ B w h.fits) ?_
    exact bind_eq e1 rfl
  · dsimp only
    rw [hz p]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro (⟨a, b, -⟩ | ⟨a, b, -⟩) <;> omega

theorem ref_ok (s : Slice Std.U8) : RefInst.as_ref s = .ok s := rfl

/-- `DecoderWork::add_original_shard` of a marked original. -/
theorem dec_add_original_ok (d : DWork) (O R B ob rb n w : Std.Usize) (os rs : Nat → List Std.U8)
    (gO gR : Nat → Bool) (hp : Place O R B ob rb n w) (hd : DOk d O R B ob rb n w)
    (i : Std.Usize) (j : Nat) (hi : i.val < O.val) (hj : j ≤ R.val)
    (ha : Added d B.val ob.val rb.val os rs gO gR i.val j) (hg : gO i.val = true)
    (s : Slice Std.U8) (hs : s.val = os i.val) (hB : s.val.length = B.val) :
    ∃ d' : DWork, rate.decoder_work.DecoderWork.add_original_shard RefInst d i s =
        .ok (core.result.Result.Ok (), d') ∧ DOk d' O R B ob rb n w ∧
      Added d' B.val ob.val rb.val os rs gO gR (i.val + 1) j := by
  have q1 := hp.obn
  have q2 := hp.rbn
  have q3 := hp.disj
  have q4 := hp.n65
  have f1 := hp.fits.even
  have f2 := hp.fits.le
  have f3 := hp.fits.bound
  have f4 : 1 * w.val ≤ n.val * w.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨pos, e1, hpos⟩ := add_ok ob i (by scalar_tac)
  have hb : bit d.received pos.val = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases (ha.bits _).mp h with ⟨_, h, _⟩ | ⟨_, _, _⟩ <;> omega
  have hcn : d.shards.shard_count.val = n.val := by rw [hd.count]
  have hcw : d.shards.shard_chunk_count.val = w.val := by rw [hd.chunks]
  obtain ⟨s', e2, u, k1, k2⟩ := insert.lanes d.shards pos s hd.wf (by omega) (by omega) (by omega)
    (by omega)
  have hc := marks_le gO i.val
  obtain ⟨c, e3, hc'⟩ := add_ok d.original_received_count 1#usize (by rw [ha.cO]; scalar_tac)
  have hc'' : c.val = d.original_received_count.val + 1 := hc'
  obtain ⟨b', e4, l1, l2⟩ := bit_set_ok d.received pos true (by have := hd.lenO; omega)
  refine ⟨{ d with original_received_count := c, received := b', shards := s' }, ?_, ?_, ?_⟩
  · unfold rate.decoder_work.DecoderWork.add_original_shard
    rw [hd.original, hd.obase, hd.bytes, ite_eq_right (by scalar_tac)]
    refine bind_eq e1 ?_
    refine bind_eq (ref_ok s) ?_
    refine bind_eq (bit_index_ok d.received pos) ?_
    rw [hb]
    have hne : (Slice.len s != B) = false := by
      have : Slice.len s = B := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hB)
      rw [this]
      simp
    simp only [Bool.false_eq_true, ite_false, hne]
    refine bind_eq e2 ?_
    refine bind_eq e3 ?_
    exact bind_eq e4 rfl
  · exact ⟨hd.original, hd.recovery, hd.bytes, hd.obase, hd.rbase, u.1.trans hd.count,
      u.2.1.trans hd.chunks, u.wf hd.wf, by dsimp only; rw [l1]; exact hd.lenO,
      by dsimp only; rw [l1]; exact hd.lenR⟩
  · have other : ∀ q < n.val, q ≠ pos.val → ∀ k < B.val / 2,
        laneV (sview s') k q = laneV (sview d.shards) k q := by
      intro q hq hne k hk
      have hkl : k < lanes (sview d.shards) := by show k < 32 * d.shards.shard_chunk_count.val; omega
      rw [laneV_chunks _ _ _ hkl, laneV_chunks _ _ _ (by rw [u.lanes]; exact hkl),
        k1 q (by omega) hne]
    refine ⟨fun p => ?_, ?_, ha.cR, ?_, ?_⟩
    · dsimp only
      rw [l2 p]
      by_cases hpp : p = pos.val
      · rw [ite_eq_left hpp]
        refine ⟨fun _ => Or.inl ⟨by omega, by omega, ?_⟩, fun _ => rfl⟩
        rw [show p - ob.val = i.val by omega]
        exact hg
      · rw [ite_eq_right hpp, ha.bits p]
        constructor
        · rintro (⟨a, b, c⟩ | h)
          · exact Or.inl ⟨a, by omega, c⟩
          · exact Or.inr h
        · rintro (⟨a, b, c⟩ | h)
          · exact Or.inl ⟨a, by omega, c⟩
          · exact Or.inr h
    · dsimp only
      rw [marks_succ, hc'', ha.cO, ite_eq_left hg]
    · intro x hx hgx k hk
      dsimp only
      by_cases hxi : x = i.val
      · subst hxi
        rw [← hpos, k2 k (by omega), hs]
      · rw [other _ (by omega) (by omega) k hk]
        exact ha.laneO x (by omega) hgx k hk
    · intro x hx hgx k hk
      dsimp only
      rw [other _ (by omega) (by omega) k hk]
      exact ha.laneR x hx hgx k hk

/-- `DecoderWork::add_recovery_shard` of a marked recovery shard. -/
theorem dec_add_recovery_ok (d : DWork) (O R B ob rb n w : Std.Usize) (os rs : Nat → List Std.U8)
    (gO gR : Nat → Bool) (hp : Place O R B ob rb n w) (hd : DOk d O R B ob rb n w)
    (i : Nat) (j : Std.Usize) (hi : i ≤ O.val) (hj : j.val < R.val)
    (ha : Added d B.val ob.val rb.val os rs gO gR i j.val) (hg : gR j.val = true)
    (s : Slice Std.U8) (hs : s.val = rs j.val) (hB : s.val.length = B.val) :
    ∃ d' : DWork, rate.decoder_work.DecoderWork.add_recovery_shard RefInst d j s =
        .ok (core.result.Result.Ok (), d') ∧ DOk d' O R B ob rb n w ∧
      Added d' B.val ob.val rb.val os rs gO gR i (j.val + 1) := by
  have q1 := hp.obn
  have q2 := hp.rbn
  have q3 := hp.disj
  have q4 := hp.n65
  have f1 := hp.fits.even
  have f2 := hp.fits.le
  have f3 := hp.fits.bound
  have f4 : 1 * w.val ≤ n.val * w.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨pos, e1, hpos⟩ := add_ok rb j (by scalar_tac)
  have hb : bit d.received pos.val = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases (ha.bits _).mp h with ⟨_, h, _⟩ | ⟨_, _, _⟩ <;> omega
  have hcn : d.shards.shard_count.val = n.val := by rw [hd.count]
  have hcw : d.shards.shard_chunk_count.val = w.val := by rw [hd.chunks]
  obtain ⟨s', e2, u, k1, k2⟩ := insert.lanes d.shards pos s hd.wf (by omega) (by omega) (by omega)
    (by omega)
  have hc := marks_le gR j.val
  obtain ⟨c, e3, hc'⟩ := add_ok d.recovery_received_count 1#usize (by rw [ha.cR]; scalar_tac)
  have hc'' : c.val = d.recovery_received_count.val + 1 := hc'
  obtain ⟨b', e4, l1, l2⟩ := bit_set_ok d.received pos true (by have := hd.lenR; omega)
  refine ⟨{ d with recovery_received_count := c, received := b', shards := s' }, ?_, ?_, ?_⟩
  · unfold rate.decoder_work.DecoderWork.add_recovery_shard
    rw [hd.recovery, hd.rbase, hd.bytes, ite_eq_right (by scalar_tac)]
    refine bind_eq e1 ?_
    refine bind_eq (ref_ok s) ?_
    refine bind_eq (bit_index_ok d.received pos) ?_
    rw [hb]
    have hne : (Slice.len s != B) = false := by
      have : Slice.len s = B := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hB)
      rw [this]
      simp
    simp only [Bool.false_eq_true, ite_false, hne]
    refine bind_eq e2 ?_
    refine bind_eq e3 ?_
    exact bind_eq e4 rfl
  · exact ⟨hd.original, hd.recovery, hd.bytes, hd.obase, hd.rbase, u.1.trans hd.count,
      u.2.1.trans hd.chunks, u.wf hd.wf, by dsimp only; rw [l1]; exact hd.lenO,
      by dsimp only; rw [l1]; exact hd.lenR⟩
  · have other : ∀ q < n.val, q ≠ pos.val → ∀ k < B.val / 2,
        laneV (sview s') k q = laneV (sview d.shards) k q := by
      intro q hq hne k hk
      have hkl : k < lanes (sview d.shards) := by show k < 32 * d.shards.shard_chunk_count.val; omega
      rw [laneV_chunks _ _ _ hkl, laneV_chunks _ _ _ (by rw [u.lanes]; exact hkl),
        k1 q (by omega) hne]
    refine ⟨fun p => ?_, ha.cO, ?_, ?_, ?_⟩
    · dsimp only
      rw [l2 p]
      by_cases hpp : p = pos.val
      · rw [ite_eq_left hpp]
        refine ⟨fun _ => Or.inr ⟨by omega, by omega, ?_⟩, fun _ => rfl⟩
        rw [show p - rb.val = j.val by omega]
        exact hg
      · rw [ite_eq_right hpp, ha.bits p]
        constructor
        · rintro (h | ⟨a, b, c⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, by omega, c⟩
        · rintro (h | ⟨a, b, c⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, by omega, c⟩
    · dsimp only
      rw [marks_succ, hc'', ha.cR, ite_eq_left hg]
    · intro x hx hgx k hk
      dsimp only
      rw [other _ (by omega) (by omega) k hk]
      exact ha.laneO x hx hgx k hk
    · intro x hx hgx k hk
      dsimp only
      by_cases hxi : x = j.val
      · subst hxi
        rw [← hpos, k2 k (by omega), hs]
      · rw [other _ (by omega) (by omega) k hk]
        exact ha.laneR x (by omega) hgx k hk

theorem Added.skip_original {d : DWork} {B ob rb : Nat} {os rs : Nat → List Std.U8}
    {gO gR : Nat → Bool} {i j : Nat} (ha : Added d B ob rb os rs gO gR i j) (hg : gO i = false) :
    Added d B ob rb os rs gO gR (i + 1) j := by
  refine ⟨fun p => ?_, ?_, ha.cR, fun x hx hgx => ha.laneO x ?_ hgx, ha.laneR⟩
  · rw [ha.bits p]
    constructor
    · rintro (⟨a, b, c⟩ | h)
      · exact Or.inl ⟨a, by omega, c⟩
      · exact Or.inr h
    · rintro (⟨a, b, c⟩ | h)
      · refine Or.inl ⟨a, ?_, c⟩
        by_cases hp : p = ob + i
        · rw [show p - ob = i by omega, hg] at c
          exact absurd c (by decide)
        · omega
      · exact Or.inr h
  · rw [ha.cO, marks_succ, hg]
    rfl
  · by_cases hxi : x = i
    · rw [hxi, hg] at hgx
      exact absurd hgx (by decide)
    · omega

theorem Added.skip_recovery {d : DWork} {B ob rb : Nat} {os rs : Nat → List Std.U8}
    {gO gR : Nat → Bool} {i j : Nat} (ha : Added d B ob rb os rs gO gR i j) (hg : gR j = false) :
    Added d B ob rb os rs gO gR i (j + 1) := by
  refine ⟨fun p => ?_, ha.cO, ?_, ha.laneO, fun x hx hgx => ha.laneR x ?_ hgx⟩
  · rw [ha.bits p]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega, c⟩
    · rintro (h | ⟨a, b, c⟩)
      · exact Or.inl h
      · refine Or.inr ⟨a, ?_, c⟩
        by_cases hp : p = rb + j
        · rw [show p - rb = j by omega, hg] at c
          exact absurd c (by decide)
        · omega
  · rw [ha.cR, marks_succ, hg]
    rfl
  · by_cases hxi : x = j
    · rw [hxi, hg] at hgx
      exact absurd hgx (by decide)
    · omega

/-! ## After the transforms -/

/-- The work buffer with the bytes of the view `v`. -/
abbrev withView (d : DWork) (v : View) : DWork :=
  { d with shards := { d.shards with data := { slice := v.data } } }

/-- The last steps of a decode: both calls of `undo_last_chunk_encoding`. -/
theorem dec_undo_ok (d : DWork) (O R B ob rb n w : Std.Usize) (hp : Place O R B ob rb n w)
    (hd : DOk d O R B ob rb n w) (v : View) (hu : Upd (sview d.shards) v) (cr : Bool) :
    ∃ d1 d2 : DWork, rate.decoder_work.DecoderWork.undo_last_chunk_encoding (withView d v) =
        .ok d1 ∧
      (if cr then rate.decoder_work.DecoderWork.undo_last_chunk_encoding_recovery d1
        else .ok d1) = .ok d2 ∧ DOk d2 O R B ob rb n w ∧ d2.received = d.received ∧
      ∀ i < O.val, ∀ k < B.val / 2,
        byteElem (shardBytes (sview d2.shards) (ob.val + i) B.val) k = laneV v k (ob.val + i) := by
  have q1 := hp.obn
  have q2 := hp.rbn
  have q3 := hp.disj
  have q4 := hp.n65
  have hsv : sview (withView d v).shards = v := by
    obtain ⟨n', w', dt⟩ := v
    obtain ⟨h1, h2, -⟩ := hu
    unfold sview
    dsimp only at h1 h2 ⊢
    rw [← show d.shards.shard_count = n' from h1.symm, ← show d.shards.shard_chunk_count = w' from h2.symm]
  have hc : (withView d v).shards.shard_count = n := hd.count
  have hw : (withView d v).shards.shard_chunk_count = w := hd.chunks
  obtain ⟨a, e1, ha⟩ := add_ok ob O (by scalar_tac)
  obtain ⟨b, e2, hb⟩ := add_ok rb R (by scalar_tac)
  have f1 := hp.fits.even
  have f2 := hp.fits.le
  have hwf : WF (sview (withView d v).shards) := by rw [hsv]; exact hu.wf hd.wf
  obtain ⟨s1, e3, u1, k1, k2⟩ := undo.lanes (withView d v).shards B ob a hwf (by rw [hc]; omega) f1
    (by rw [hw]; exact f2)
  have hc1 : s1.shard_count = n := u1.1.trans hc
  have hw1 : s1.shard_chunk_count = w := u1.2.1.trans hw
  have g1 : rate.decoder_work.DecoderWork.undo_last_chunk_encoding (withView d v) =
      .ok { d with shards := s1 } := by
    unfold rate.decoder_work.DecoderWork.undo_last_chunk_encoding
    dsimp only [withView]
    rw [hd.obase, hd.original, hd.bytes]
    refine bind_eq e1 ?_
    exact bind_eq e3 rfl
  have hk2 : ∀ i < O.val, ∀ k < B.val / 2,
      byteElem (shardBytes (sview s1) (ob.val + i) B.val) k = laneV v k (ob.val + i) := by
    intro i hi k hk
    rw [k2 (ob.val + i) (by omega) (by omega) k hk, hsv]
  cases cr with
  | false =>
    exact ⟨{ d with shards := s1 }, { d with shards := s1 }, g1, rfl,
      ⟨hd.original, hd.recovery, hd.bytes, hd.obase, hd.rbase, hc1, hw1, u1.wf hwf, hd.lenO,
        hd.lenR⟩, rfl, hk2⟩
  | true =>
    obtain ⟨s2, e4, u2, k3, -⟩ := undo.lanes s1 B rb b (u1.wf hwf) (by rw [hc1]; omega) f1
      (by rw [hw1]; exact f2)
    refine ⟨{ d with shards := s1 }, { d with shards := s2 }, g1, ?_,
      ⟨hd.original, hd.recovery, hd.bytes, hd.obase, hd.rbase, u2.1.trans hc1, u2.2.1.trans hw1,
        u2.wf (u1.wf hwf), hd.lenO, hd.lenR⟩, rfl, ?_⟩
    · rw [ite_eq_left rfl]
      unfold rate.decoder_work.DecoderWork.undo_last_chunk_encoding_recovery
      dsimp only
      rw [hd.rbase, hd.recovery, hd.bytes]
      refine bind_eq e2 ?_
      exact bind_eq e4 rfl
    · intro i hi k hk
      have : shardBytes (sview s2) (ob.val + i) B.val = shardBytes (sview s1) (ob.val + i) B.val := by
        unfold shardBytes
        rw [k3 (ob.val + i) (by rw [hc1]; omega) (by omega)]
      dsimp only
      rw [this]
      exact hk2 i hi k hk

/-- `DecoderWork::reset_received` returns. -/
theorem dec_reset_received_ok (d : DWork) :
    ∃ d', rate.decoder_work.DecoderWork.reset_received d = .ok d' := by
  obtain ⟨b, e, -⟩ := bit_clear_ok d.received
  unfold rate.decoder_work.DecoderWork.reset_received
  exact ⟨_, bind_eq e rfl⟩

theorem dec_drop_ok (d : DWork) :
    ∃ y, decoder_result.DecoderResult.drop_glue { work := d } = .ok y := by
  obtain ⟨d', e⟩ := dec_reset_received_ok d
  unfold decoder_result.DecoderResult.drop_glue
    decoder_result.DecoderResult.Insts.CoreOpsDropDrop.drop
  exact ⟨_, bind_eq e rfl⟩

/-! ## The restored originals -/

/-- What the result holds for the original `i`. -/
def Holds (d : DWork) (B ob i : Nat) (o : Option (alloc.vec.Vec Std.U8)) : Prop :=
  if bit d.received (ob + i) = true then o = none
  else ∃ v, o = some v ∧ v.val = shardBytes (sview d.shards) (ob + i) B

theorem restored_original_ok (d : DWork) (O R B ob rb n w i : Std.Usize)
    (hp : Place O R B ob rb n w) (hd : DOk d O R B ob rb n w) (hi : i.val < O.val) :
    ∃ o, formal.environment.codec.restored_original { work := d } i = .ok o ∧
      Holds d B.val ob.val i.val o := by
  have q1 := hp.obn
  have q4 := hp.n65
  have f2 := hp.fits.le
  have f3 := hp.fits.bound
  have f4 : 1 * w.val ≤ n.val * w.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨pos, e1, hpos⟩ := add_ok ob i (by scalar_tac)
  unfold formal.environment.codec.restored_original decoder_result.DecoderResult.original
    rate.decoder_work.DecoderWork.original Holds
  dsimp only
  rw [hd.original, hd.obase, hd.bytes, ite_eq_right (by scalar_tac), ← hpos]
  cases hb : bit d.received pos.val with
  | true =>
    refine ⟨none, ?_, rfl⟩
    refine bind_eq (x := none) ?_ rfl
    refine bind_eq e1 ?_
    refine bind_eq (bit_index_ok d.received pos) ?_
    rw [hb]
    rfl
  | false =>
    obtain ⟨c, f, r, g1, g2, g3, hr⟩ := shard_prefix_ok d.shards pos B hd.wf
      (by rw [hd.count]; omega) (by rw [hd.chunks]; exact f2) (by rw [hd.chunks]; omega)
    obtain ⟨v, e5, hv⟩ := exists_of_spec (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 r
      (fun _ _ => rfl))
    refine ⟨some v, ?_, ?_⟩
    · refine bind_eq (x := some r) ?_ (bind_eq e5 rfl)
      refine bind_eq e1 ?_
      refine bind_eq (bit_index_ok d.received pos) ?_
      rw [hb]
      refine bind_eq g1 ?_
      refine bind_eq g2 ?_
      exact bind_eq g3 rfl
    · rw [ite_eq_right (by decide)]
      refine ⟨v, rfl, ?_⟩
      rw [← hr, hv]
      rfl

theorem restored_loop_ok (m : Nat) (d : DWork) (O R B ob rb n w i : Std.Usize)
    (hp : Place O R B ob rb n w) (hd : DOk d O R B ob rb n w)
    (sh : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (hm : m = O.val - i.val)
    (hi : i.val ≤ O.val) (hl : sh.val.length = i.val)
    (hs : ∀ j < i.val, Holds d B.val ob.val j sh.val[j]!) :
    ∃ r, formal.environment.codec.restored_originals_loop d O sh i = .ok r ∧
      r.val.length = O.val ∧ ∀ j < O.val, Holds d B.val ob.val j r.val[j]! := by
  have q1 := hp.obn
  have q4 := hp.n65
  induction m generalizing sh i with
  | zero =>
    refine ⟨sh, ?_, by omega, fun j hj => hs j (by omega)⟩
    unfold formal.environment.codec.restored_originals_loop
    rw [ite_eq_right (by scalar_tac)]
  | succ m ih =>
    obtain ⟨o, e1, ho⟩ := restored_original_ok d O R B ob rb n w i hp hd (by omega)
    obtain ⟨sh1, e2, h2⟩ := exists_of_spec (alloc.vec.Vec.push_spec sh o (by scalar_tac))
    obtain ⟨i1, e3, h3'⟩ := add_ok i 1#usize (by scalar_tac)
    have h3 : i1.val = i.val + 1 := h3'
    obtain ⟨r, e4, k1, k2⟩ := ih i1 sh1 (by omega) (by omega)
      (by rw [h2, List.length_append, hl, h3]; rfl) (by
        intro j hj
        rw [h2, get_append]
        by_cases hji : j < i.val
        · rw [ite_eq_left (by omega)]
          exact hs j hji
        · rw [ite_eq_right (by omega), hl, show j = i.val by omega, Nat.sub_self]
          exact ho)
    refine ⟨r, ?_, k1, k2⟩
    unfold formal.environment.codec.restored_originals_loop
    rw [ite_eq_left (by scalar_tac)]
    refine bind_eq e1 ?_
    refine bind_eq e2 ?_
    exact bind_eq e3 e4

theorem restored_originals_ok (d : DWork) (O R B ob rb n w : Std.Usize)
    (hp : Place O R B ob rb n w) (hd : DOk d O R B ob rb n w) :
    ∃ r back, formal.environment.codec.restored_originals { work := d } O =
        .ok (r, { work := d }, back) ∧ r.val.length = O.val ∧
      ∀ j < O.val, Holds d B.val ob.val j r.val[j]! := by
  obtain ⟨r, e, h1, h2⟩ := restored_loop_ok _ d O R B ob rb n w 0#usize hp hd
    (alloc.vec.Vec.new (Option (alloc.vec.Vec Std.U8))) rfl (Nat.zero_le _) (by simp)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨r, fun x => x, ?_, h1, h2⟩
  unfold formal.environment.codec.restored_originals
  exact bind_eq e rfl

/-! ## The claims' counting and comparison -/

theorem slice_bool_index_ok (s : Slice Bool) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := exists_of_spec (Slice.index_usize_spec s i h)
  rw [e, hx, getElem!_pos s.val i.val h]

theorem slice_vec_index_ok (s : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = .ok s.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := exists_of_spec (Slice.index_usize_spec s i h)
  rw [e, hx, getElem!_pos s.val i.val h]

theorem count_loop_ok (m : Nat) (s : Slice Bool) (count i : Std.Usize)
    (hm : m = s.val.length - i.val) (hi : i.val ≤ s.val.length)
    (hc : count.val = marks (fun x => s.val[x]!) i.val) :
    ∃ r, formal.environment.codec.count_received_loop s count i = .ok r ∧
      r.val = marks (fun x => s.val[x]!) s.val.length := by
  have hs := s.property
  induction m generalizing count i with
  | zero =>
    refine ⟨count, ?_, by rw [hc, show i.val = s.val.length by omega]⟩
    unfold formal.environment.codec.count_received_loop
    simp only []
    rw [ite_eq_right (by scalar_tac)]
  | succ m ih =>
    have hle := marks_le (fun x => s.val[x]!) i.val
    obtain ⟨i1, e1, h1'⟩ := add_ok i 1#usize (by scalar_tac)
    have h1 : i1.val = i.val + 1 := h1'
    obtain ⟨c1, e2, h2'⟩ := add_ok count 1#usize (by scalar_tac)
    have h2 : c1.val = count.val + 1 := h2'
    have hms := marks_succ (fun x => s.val[x]!) i.val
    unfold formal.environment.codec.count_received_loop
    simp only []
    rw [ite_eq_left (by scalar_tac), slice_bool_index_ok s i (by omega)]
    simp only [Std.bind_ok]
    cases hb : s.val[i.val]! with
    | true =>
      rw [hb, ite_eq_left rfl] at hms
      obtain ⟨r, e3, h3⟩ := ih c1 i1 (by omega) (by omega) (by rw [h1]; omega)
      refine ⟨r, ?_, h3⟩
      rw [ite_eq_left rfl]
      refine bind_eq e2 ?_
      exact bind_eq e1 e3
    | false =>
      rw [hb, ite_eq_right (by decide)] at hms
      obtain ⟨r, e3, h3⟩ := ih count i1 (by omega) (by omega) (by rw [h1]; omega)
      refine ⟨r, ?_, h3⟩
      rw [ite_eq_right (by decide)]
      exact bind_eq rfl (bind_eq e1 e3)

theorem count_received_ok (s : Slice Bool) :
    ∃ r, formal.environment.codec.count_received s = .ok r ∧
      r.val = marks (fun x => s.val[x]!) s.val.length :=
  count_loop_ok _ s 0#usize 0#usize rfl (Nat.zero_le _) rfl

theorem allM_self (l : List Std.U8) :
    List.allM (m := Result) (fun (x : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq x.1 x.2)
      (List.zip l l) = .ok true := by
  induction l with
  | nil =>
    simp only [List.zip_nil_left, List.allM_nil]
    rfl
  | cons a l ih =>
    rw [List.zip_cons_cons, List.allM_cons]
    refine bind_eq (x := true) (by simp [liftFun2]) ?_
    rw [ite_eq_left rfl]
    exact ih

/-- Vectors of the same bytes compare equal. -/
theorem vec_eq_ok (a b : alloc.vec.Vec Std.U8) (h : a.val = b.val) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = .ok true := by
  have : a = b := alloc.vec.Vec.ext a b h
  subst this
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  rw [ite_eq_left rfl]
  exact allM_self a.val

end
end
end commonware_cryptography.reed_solomon.production
