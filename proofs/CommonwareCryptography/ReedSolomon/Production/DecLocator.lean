module
public import CommonwareCryptography.ReedSolomon.Production.DecLoops
public import CommonwareCryptography.ReedSolomon.DecodeHigh
public import CommonwareCryptography.ReedSolomon.DecodeLow

/-! # The erasure locators of production's decoders

`eval_erasures` of the high rate, and `eval_direct` and `eval_walsh` of the low rate, leave the
logarithms that the theorems about the model's decoders assume. Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.walsh
open commonware_cryptography.reed_solomon.locator commonware_cryptography.reed_solomon.fwht
open commonware_cryptography.reed_solomon.low (np2 known erasedLow mem_known)
open commonware_cryptography.reed_solomon.low_locator (lsum klist)
open commonware_cryptography.reed_solomon.locator_field (gx locProd logZ)
open commonware_cryptography.reed_solomon.high_decode (Er)
@[expose] public section
noncomputable section

/-! ## The convolution -/

/-- Entry `i` of `r` is the convolution of the kernel of the logarithms with `er`. -/
def IsConv (log : Table) (k m : Nat) (er r : Slice Std.U16) : Prop :=
  r.val.length = 2 ^ k ∧ ∃ kernel : Slice Std.U16,
    (∀ j < 2 ^ k, zf kernel j = 2 ^ (16 - k) * wht k (logZ log) j) ∧
    ∀ i < 2 ^ k, zf r i = locator.convolve k m (zf kernel) (zf er) i

theorem isConv_of (log : Table) (k : Nat) (hk : k ≤ 16) (n m : Std.Usize) (hn : n.val = 2 ^ k)
    (er r : Slice Std.U16) (w : alloc.vec.Vec Std.U16) (hl : er.val.length = 2 ^ k)
    (hm : m.val ≤ 2 ^ k) (hw : lawful.environment.model.fwht.new_log_walsh n log = .ok w)
    (hr : lawful.environment.model.fwht.convolve er m w.slice = .ok r) :
    IsConv log k m.val er r := by
  have h1 := log_walsh.spec k n log hk hn
  rw [hw, WP.spec_ok] at h1
  have h2 := convolve.spec k er w.slice m hk hl h1.1 hm
  rw [hr, WP.spec_ok] at h2
  exact ⟨h2.1, w.slice, h1.2, h2.2⟩

theorem eval_locator_ok (t : ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (er : Slice Std.U16) (en : Std.Usize) (k : Nat) (hk : k ≤ 16) (hl : er.val.length = 2 ^ k)
    (hen : np2 en.val = 2 ^ k) :
    ∃ r, rate.eval_locator SInst er en = .ok r ∧ IsConv t.log k en.val er r := by
  have h65 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  have hle : en.val ≤ 2 ^ k := by rw [← hen]; exact low.le_np2 _
  obtain ⟨c, hc, hcv, -⟩ := next_pow2_ok en (by omega)
  have hsl : (Slice.len er).val = 2 ^ k := by rw [Slice.len_val]; exact hl
  have hnc : Slice.len er = c := UScalar.eq_of_val_eq (by rw [hcv, hen, hsl])
  unfold rate.eval_locator
  simp only [hc, Std.bind_ok]
  rw [massert_ok _ hnc]
  simp only [Std.bind_ok]
  by_cases h16 : k = 16
  · subst h16
    have hG : Slice.len er = engine.GF_ORDER := UScalar.eq_of_val_eq (by
      rw [hsl]; simp [engine.GF_ORDER])
    rw [ite_eq_left hG]
    obtain ⟨w, v, h1, h2, h3, -⟩ := get_log_walsh_eq t ht 65536#usize rfl
    have hl' : er.len = 65536#usize := by rw [hG]; simp [engine.GF_ORDER]
    have hl65 : er.val.length = 65536 := hl
    obtain ⟨T, hT⟩ : ∃ T : Table, T = Array.from er.val (by simpa using hl65) := ⟨_, rfl⟩
    have hTs : T.to_slice = er := by
      rw [Slice.eq_iff, to_slice_val, hT, Array.from_val]
    obtain ⟨r, h4, h5⟩ := eval_poly_eq w h1 T en (by omega)
    rw [hTs] at h5
    refine ⟨r.to_slice, ?_, isConv_of t.log 16 hk 65536#usize en rfl er r.to_slice v hl hle h2
      (by rw [h3]; exact h5)⟩
    unfold core.array.TryFromMutArraySlice.try_from
    rw [dite_eq_left hl']
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [← hT]
    refine bind_eq (x := r) h4 ?_
    have hrl : r.val.length = er.val.length := by simp [hl65]
    rw [ite_eq_left (show r.length = er.length from hrl)]
    congr 1
  · have hk' : k < 16 := by omega
    have hlt : 2 ^ k < 65536 := Nat.pow_lt_pow_right (a := 2) (n := 16) (by decide) hk'
    rw [ite_eq_right (fun h => by
      have := congrArg UScalar.val h
      rw [hsl] at this
      simp [engine.GF_ORDER] at this
      omega)]
    obtain ⟨v, h1, h2, -⟩ := get_short_log_walsh_eq t ht (Slice.len er) k hk' hsl
    have hvl : v.slice.val.length = 2 ^ k := by
      have := log_walsh.spec k (Slice.len er) t.log hk hsl
      rw [h2, WP.spec_ok] at this
      exact this.1
    obtain ⟨r, h3, h4, -⟩ := eval_poly_short_eq k hk' er v.slice en hl h1 hvl hle
    exact ⟨r, h3, isConv_of t.log k hk _ en hsl er r v hl hle h2 h4⟩

/-! ## The high rate -/

section high
open rate.rate_high

/-- Both loops of `eval_erasures`, as the model's `mark_missing`. -/
theorem mark_loop0 (n : Nat) (it : URange) (er : Slice Std.U16) (fl : Bits)
    (hn : it.end.val - it.start.val = n) :
    eval_erasures_loop0 it er fl =
      lawful.environment.model.schedule.mark_missing_loop RInst er (flagsOf fl) it.end it.start := by
  induction n generalizing it er with
  | zero =>
    unfold eval_erasures_loop0 lawful.environment.model.schedule.mark_missing_loop
    rw [ite_eq_right (show ¬ it.start < it.end by scalar_tac)]
    exact bind_eq (range_next_none it (by omega)) rfl
  | succ n ih =>
    unfold eval_erasures_loop0 lawful.environment.model.schedule.mark_missing_loop
    rw [ite_eq_left (show it.start < it.end by scalar_tac)]
    obtain ⟨s, hsv, hnext⟩ := range_next_some it (by omega)
    obtain ⟨s', g, gv⟩ := add_ok it.start 1#usize (by scalar_tac)
    have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
    subst this
    refine bind_eq hnext ?_
    refine bind_eq (bit_index_ok fl it.start) ?_
    symm
    refine bind_eq (flags_received fl it.start) ?_
    symm
    have hih := fun er' => ih { start := s', «end» := it.end } er' (by dsimp only; omega)
    dsimp only at hih
    cases bit fl it.start.val
    · simp only [Bool.false_eq_true, ite_false, g, Std.bind_ok, hih]
    · simp only [ite_true, g, Std.bind_ok, hih]

theorem mark_loop1 (n : Nat) (it : URange) (er : Slice Std.U16) (fl : Bits)
    (hn : it.end.val - it.start.val = n) :
    eval_erasures_loop1 it er fl =
      lawful.environment.model.schedule.mark_missing_loop RInst er (flagsOf fl) it.end it.start := by
  induction n generalizing it er with
  | zero =>
    unfold eval_erasures_loop1 lawful.environment.model.schedule.mark_missing_loop
    rw [ite_eq_right (show ¬ it.start < it.end by scalar_tac)]
    exact bind_eq (range_next_none it (by omega)) rfl
  | succ n ih =>
    unfold eval_erasures_loop1 lawful.environment.model.schedule.mark_missing_loop
    rw [ite_eq_left (show it.start < it.end by scalar_tac)]
    obtain ⟨s, hsv, hnext⟩ := range_next_some it (by omega)
    obtain ⟨s', g, gv⟩ := add_ok it.start 1#usize (by scalar_tac)
    have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
    subst this
    refine bind_eq hnext ?_
    refine bind_eq (bit_index_ok fl it.start) ?_
    symm
    refine bind_eq (flags_received fl it.start) ?_
    symm
    have hih := fun er' => ih { start := s', «end» := it.end } er' (by dsimp only; omega)
    dsimp only at hih
    cases bit fl it.start.val
    · simp only [Bool.false_eq_true, ite_false, g, Std.bind_ok, hih]
    · simp only [ite_true, g, Std.bind_ok, hih]

theorem fill_ones_ok (er : Slice Std.U16) (a b : Std.Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ er.val.length) :
    ∃ s back s1, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16) er { start := a, «end» := b } =
          .ok (s, back) ∧ core.slice.Slice.fill core.clone.CloneU16 s 1#u16 = .ok s1 ∧
      (back s1).val.length = er.val.length ∧
      ∀ j, sget (back s1) j = if a.val ≤ j ∧ j < b.val then 1 else sget er j := by
  obtain ⟨⟨s, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := b } er h1 h2)
  obtain ⟨s1, e1, r1, r2⟩ := exists_of_spec
    (core.slice.Slice.fill.spec core.clone.CloneU16 s 1#u16 (by simp))
  have q2' : s.val.length = b.val - a.val := q2
  have r2' : s1.val = List.replicate (b.val - a.val) 1#u16 := by rw [r2, ← q2']
  have hb : (back s1).val = er.val.setSlice! a.val s1.val := by rw [q3, Slice.setSlice!_val]
  have hsl : s1.val.length = b.val - a.val := by rw [r2', List.length_replicate]
  refine ⟨s, back, s1, e, e1, by rw [hb, List.length_setSlice!], fun j => ?_⟩
  unfold sget
  rw [hb, get_setSlice _ _ _ _ (by omega)]
  by_cases hc : a.val ≤ j ∧ j < b.val
  · rw [ite_eq_left hc, ite_eq_left (by omega), r2',
      getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- `rate_high::eval_erasures` leaves the logarithms of the locator of the erased positions. -/
theorem eval_erasures_ok (t : ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (er : Slice Std.U16) (O R : Std.Usize) (fl : Bits) (mu k : Nat)
    (hch : high_encode.Chunk O.val R.val (2 ^ mu) mu) (hk : k ≤ 16)
    (hl : er.val.length = 2 ^ k) (hn : np2 (2 ^ mu + O.val) = 2 ^ k) (hz : ∀ j, sget er j = 0) :
    ∃ r, eval_erasures SInst er O R fl = .ok r ∧ r.val.length = 2 ^ k ∧
      ∀ i < 2 ^ k, zf r i =
        ∑ j ∈ (Er (flagsOf fl) O.val R.val (2 ^ mu)).erase i, logZ t.log (i ^^^ j) := by
  have hle : 2 ^ mu + O.val ≤ 2 ^ k := by rw [← hn]; exact low.le_np2 _
  have h65 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  have hmu := hch.mu_le
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hch
  obtain ⟨c, hc, hcv, -⟩ := next_pow2_ok R (by omega)
  rw [← low.np2_eq R.val mu hR1 hR2] at hcv
  obtain ⟨en, he, hev⟩ := add_ok c O (by scalar_tac)
  rw [hcv] at hev
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨er1, e1, hl1, hv1⟩ := exists_of_spec
    (high_decode.mark_missing_loop.spec er (flagsOf fl) R 0#usize (by omega))
  obtain ⟨s, back, s1, e2, e3, hl2, hv2⟩ := fill_ones_ok er1 R c (by omega) (by omega)
  obtain ⟨er3, e4, hl3, hv3⟩ := exists_of_spec
    (high_decode.mark_missing_loop.spec (back s1) (flagsOf fl) en c (by omega))
  obtain ⟨r, e5, hrl, kernel, hK, hr⟩ := eval_locator_ok t ht er3 en k hk (by omega)
    (by rw [hev]; exact hn)
  refine ⟨r, ?_, hrl, ?_⟩
  · unfold eval_erasures
    refine bind_eq hc ?_
    refine bind_eq he ?_
    refine bind_eq (x := er1) ?_ ?_
    · rw [mark_loop0 _ _ _ _ rfl]
      exact e1
    refine bind_eq e2 ?_
    refine bind_eq e3 ?_
    refine bind_eq (x := er3) ?_ e5
    rw [mark_loop1 _ _ _ _ rfl]
    exact e4
  · apply high_decode.locator_high_sum er3 kernel r O.val R.val en.val (flagsOf fl) k mu t.log hk
      hev hle _ hK hr
    intro j
    rw [hv3 j, hv2 j, hv1 j, hz j]
    simp only [Er, Finset.mem_filter, Finset.mem_range]
    by_cases hr : high_decode.recv (flagsOf fl) j = false
    · simp only [hr, true_or, and_true]
      split_ifs <;> first | rfl | omega
    · have hr' : high_decode.recv (flagsOf fl) j = true := by simpa using hr
      simp only [hr', Bool.true_eq_false, and_false, false_or, ↓reduceIte]
      split_ifs <;> first | rfl | omega

end high

/-! ## The low rate -/

section low
open rate.rate_low

theorem range_contains_ok (a b i : Std.Usize) :
    core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize { start := a, «end» := b } i =
      .ok (decide (a.val ≤ i.val ∧ i.val < b.val)) := by
  apply ok_of_spec
  unfold core.ops.range.Range.contains
  try unfold core.ops.range.RangeBounds.contains.default
  try simp only [core.ops.range.RangeBoundsRange, core.ops.range.RangeBoundsRange.start_bound,
    core.ops.range.RangeBoundsRange.end_bound, Std.bind_ok]
  try simp only [core.cmp.impls.PartialOrdShared.le, core.cmp.impls.PartialOrdShared.lt]
  by_cases h1 : a.val ≤ i.val <;> by_cases h2 : i.val < b.val <;>
    simp [h1, h2, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.le,
      core.cmp.impls.PartialOrdUsize.lt]

/-- The loop of `eval_walsh` that marks the known positions is the model's. -/
theorem walsh_loop0 (n : Nat) (it : URange) (er : Slice Std.U16) (O c : Std.Usize) (fl : Bits)
    (hn : it.end.val - it.start.val = n) :
    eval_walsh_loop0 it er O fl c =
      lawful.environment.model.schedule.indicator_low_loop RInst er O (flagsOf fl) c it.end
        it.start := by
  induction n generalizing it er with
  | zero =>
    unfold eval_walsh_loop0 lawful.environment.model.schedule.indicator_low_loop
    rw [ite_eq_right (show ¬ it.start < it.end by scalar_tac)]
    exact bind_eq (range_next_none it (by omega)) rfl
  | succ n ih =>
    unfold eval_walsh_loop0 lawful.environment.model.schedule.indicator_low_loop
    rw [ite_eq_left (show it.start < it.end by scalar_tac)]
    obtain ⟨s, hsv, hnext⟩ := range_next_some it (by omega)
    obtain ⟨s', g, gv⟩ := add_ok it.start 1#usize (by scalar_tac)
    have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
    subst this
    refine bind_eq hnext ?_
    refine bind_eq (bit_index_ok fl it.start) ?_
    symm
    refine bind_eq (flags_received fl it.start) ?_
    symm
    have hih := fun er' => ih { start := s', «end» := it.end } er' (by dsimp only; omega)
    dsimp only at hih
    cases bit fl it.start.val
    · simp only [Bool.false_eq_true, ite_false, range_contains_ok, g, Std.bind_ok, hih]
      by_cases h1 : O ≤ it.start
      · by_cases h2 : it.start < c
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (by
            have h1' : O.val ≤ it.start.val := h1
            have h2' : it.start.val < c.val := h2
            simp [h1', h2'])]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (by
            have h2' : ¬ it.start.val < c.val := h2
            simp [h2'])]
          simp only [Std.bind_ok]
      · rw [ite_eq_right h1, ite_eq_right (by
          have h1' : ¬ O.val ≤ it.start.val := h1
          simp [h1'])]
        simp only [Std.bind_ok]
    · simp only [ite_true, g, Std.bind_ok, hih]

/-- The loop of `eval_walsh` that negates the logarithms. -/
theorem walsh_loop1 (n : Nat) (a : Slice Std.U16) (it : IterMut Std.U16)
    (back : IterMut Std.U16 → IterMut Std.U16) (hn : a.val.length - it.i = n)
    (h : Writes a (fun j x => x.val = 65535 - (a.val[j]!).val) it back) :
    eval_walsh_loop1 it back ⦃ r => Filled a (fun j x => x.val = 65535 - (a.val[j]!).val)
      (r.2 r.1).slice ⦄ := by
  induction n generalizing it back with
  | zero =>
    unfold eval_walsh_loop1
    step with next_mut.spec h as ⟨o, it1, nb, ho⟩
    cases o with
    | none =>
      obtain ⟨h1, rfl, h3⟩ := ho
      simp only [WP.spec_ok, h3]
      exact h.done h1
    | some x => exact absurd ho.1 (by omega)
  | succ n ih =>
    unfold eval_walsh_loop1
    step with next_mut.spec h as ⟨o, it1, nb, ho⟩
    cases o with
    | none => exact absurd ho.1 (by omega)
    | some x =>
      obtain ⟨h1, rfl, h3, h4⟩ := ho
      simp only []
      obtain ⟨y, e, hy⟩ := neg_log_ok (a.val[it.i]!)
      simp only [e, Std.bind_ok]
      exact ih it1 _ (by omega) (h4 y hy)

/-- The locator that the low-rate decoder needs, at the positions below `en`. -/
def LowLoc (fl : Bits) (O en k : Nat) (er : Slice Std.U16) : Prop :=
  ∀ i < en, gx (sget er i) = locProd (erasedLow (flagsOf fl) O (np2 O) en (2 ^ k)) i

/-- `rate_low::eval_walsh` leaves the logarithms of the locator of the erased positions. -/
theorem eval_walsh_ok (t : ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (hT : TableSpec t.exp t.log) (er : Slice Std.U16) (O R : Std.Usize) (fl : Bits) (k : Nat)
    (hO : O.val ≤ 65536) (hk : k ≤ 16) (hl : er.val.length = 2 ^ k)
    (hn : np2 (np2 O.val + R.val) = 2 ^ k) (hz : ∀ j < 2 ^ k, sget er j = 0) :
    ∃ r, eval_walsh SInst er O R fl = .ok r ∧ r.val.length = 2 ^ k ∧
      LowLoc fl O.val (np2 O.val + R.val) k r := by
  have hle : np2 O.val + R.val ≤ 2 ^ k := by rw [← hn]; exact low.le_np2 _
  have h65 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨c, hc, hcv, -⟩ := next_pow2_ok O hO
  obtain ⟨en, he, hev⟩ := add_ok c R (by scalar_tac)
  rw [hcv] at hev
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨e1, g1, hl1, hv1⟩ := exists_of_spec
    (low_locator.indicator_low_loop.spec (2 ^ k) er O (flagsOf fl) c en 0#usize hl (by omega)
      (Nat.zero_le _) (fun x hx => by
        rw [hz x hx, ite_eq_right (fun h => absurd h.1 (Nat.not_lt_zero x))]))
  obtain ⟨e2, g2, hl2, kernel, hK, hr⟩ := eval_locator_ok t ht e1 en k hk hl1
    (by rw [hev]; exact hn)
  obtain ⟨⟨s, back⟩, g3, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := en } e2
      (by show en.val ≤ e2.val.length; omega))
  rw [List.slice_zero_j] at q1
  have q2' : s.val.length = en.val := q2
  obtain ⟨⟨im, bk⟩, g4, q4⟩ := exists_of_spec (walsh_loop1 _ s { slice := s }
    (fun im => im) rfl (Writes.init _ _))
  obtain ⟨q5, q6⟩ := q4
  have q5' : (bk im).slice.val.length = en.val := by rw [← q2']; exact q5
  refine ⟨back (bk im).slice, ?_, by rw [q3, List.length_setSlice!]; exact hl2, ?_⟩
  · unfold eval_walsh
    refine bind_eq hc ?_
    refine bind_eq he ?_
    refine bind_eq (x := e1) ?_ ?_
    · rw [walsh_loop0 _ _ _ _ _ _ rfl]
      exact g1
    refine bind_eq g2 ?_
    refine bind_eq g3 ?_
    refine bind_eq (x := ({ slice := s }, fun it => it.slice)) rfl ?_
    exact bind_eq g4 rfl
  · have hfin := low_locator.locator_low_product k e1 e2 (back (bk im).slice) kernel O.val R.val
      en.val (flagsOf fl) t.exp t.log hT hk hK hle hev
      (by rw [← hcv, show c.val + R.val = en.val by omega]; exact hv1) hr (by
        intro x hx
        unfold sget
        rw [q3, get_setSlice _ _ _ _ (by omega), q5']
        by_cases h : x < en.val
        · rw [ite_eq_left (by omega), ite_eq_left h, Nat.sub_zero, q6 x (by omega), q1, get_take,
            ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h])
    exact hfin

/-- The loop of `eval_direct` that lists the known positions is the model's. -/
theorem direct_loop0 (n : Nat) (it : URange) (O c : Std.Usize) (fl : Bits)
    (kn : Array Std.Usize 32#usize) (count : Std.Usize) (hn : it.end.val - it.start.val = n) :
    eval_direct_loop0 it O fl c kn count =
      (do let (m, l) ← lawful.environment.model.schedule.known_positions_loop RInst kn it.end O c
            (flagsOf fl) count it.start
          .ok (l, m)) := by
  induction n generalizing it kn count with
  | zero =>
    unfold eval_direct_loop0 lawful.environment.model.schedule.known_positions_loop
    rw [ite_eq_right (show ¬ it.start < it.end by scalar_tac)]
    refine bind_eq (range_next_none it (by omega)) ?_
    simp only [Std.bind_ok, uncurry_apply_pair]
  | succ n ih =>
    unfold eval_direct_loop0 lawful.environment.model.schedule.known_positions_loop
    rw [ite_eq_left (show it.start < it.end by scalar_tac)]
    obtain ⟨s, hsv, hnext⟩ := range_next_some it (by omega)
    obtain ⟨s', g, gv⟩ := add_ok it.start 1#usize (by scalar_tac)
    have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
    subst this
    refine bind_eq hnext ?_
    refine bind_eq (bit_index_ok fl it.start) ?_
    have hih := fun kn' cn' => ih { start := s', «end» := it.end } kn' cn' (by dsimp only; omega)
    dsimp only at hih
    rw [flags_received fl it.start]
    simp only [Std.bind_ok]
    have key : ∀ (kn : Array Std.Usize 32#usize), (do
          let a ← Array.update kn count it.start
          let count1 ← count + 1#usize
          eval_direct_loop0 { start := s', «end» := it.end } O fl c a count1) =
        (do
          let (m, l) ← (do
            let (known1, count1) ← (do
              let a ← Array.update kn count it.start
              let count2 ← count + 1#usize
              .ok (a, count2))
            let i1 ← it.start + 1#usize
            lawful.environment.model.schedule.known_positions_loop RInst known1 it.end O c
              (flagsOf fl) count1 i1)
          .ok (l, m)) := by
      intro kn
      simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair, g, hih]
      rfl
    cases bit fl it.start.val
    · simp only [Bool.false_eq_true, ite_false, range_contains_ok, Std.bind_ok]
      by_cases h1 : O ≤ it.start
      · by_cases h2 : it.start < c
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (by
            have h1' : O.val ≤ it.start.val := h1
            have h2' : it.start.val < c.val := h2
            simp [h1', h2'])]
          exact key kn
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (by
            have h2' : ¬ it.start.val < c.val := h2
            simp [h2'])]
          simp only [Std.bind_ok, uncurry_apply_pair, g, hih]
      · rw [ite_eq_right h1, ite_eq_right (by
          have h1' : ¬ O.val ≤ it.start.val := h1
          simp [h1'])]
        simp only [Std.bind_ok, uncurry_apply_pair, g, hih]
    · simp only [ite_true]
      exact key kn

/-- The inner loop of `eval_direct` sums the logarithms over the known positions. -/
theorem direct_inner (n : Nat) (s : Slice Std.Usize) (log : Table) (i : Std.Usize)
    (sum : Std.U32) (it : core.slice.iter.Iter Std.Usize) (hs : it.slice = s)
    (hn : s.val.length - it.i = n) (hi32 : it.i ≤ s.val.length)
    (hlen : s.val.length ≤ 32) (hmem : ∀ x ∈ s.val, x.val < 65536)
    (hi : i.val < 65536) (hsum : sum.val = lsum log (s.val.take it.i) i.val) :
    eval_direct_loop1_loop0 it log i sum ⦃ r => r.val = lsum log s.val i.val ⦄ := by
  subst hs
  induction n generalizing it sum with
  | zero =>
    unfold eval_direct_loop1_loop0 core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_right (show ¬ it.i < it.slice.len.val by simp; omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
    rw [hsum, List.take_of_length_le (by omega)]
  | succ n ih =>
    have hlt : it.i < it.slice.val.length := by omega
    unfold eval_direct_loop1_loop0
    rw [next_some it hlt]
    simp only [Std.bind_ok, uncurry_apply_pair]
    have hj : (it.slice.val[it.i]!).val < 65536 := by
      rw [getElem!_pos it.slice.val it.i hlt]
      exact hmem _ (List.getElem_mem _)
    step as ⟨i3, hi3⟩
    have hi3' : i3.val = i.val ^^^ (it.slice.val[it.i]!).val := by rw [hi3, UScalar.val_xor]
    have hx := xor_lt i.val _ hi hj
    step as ⟨i4, hi4⟩
    simp only [lift, Std.bind_ok]
    generalize hi5 : core.convert.num.FromU32U16.from i4 = i5
    have hb := low_locator.lsum_le log (it.slice.val.take it.i) i.val
    rw [List.length_take] at hb
    have hb' : sum.val ≤ 32 * 65535 := by
      rw [hsum]
      exact Nat.le_trans hb (Nat.mul_le_mul_right _ (by omega))
    have h5 : i5.val = i4.val := by
      rw [← hi5]
      exact core.convert.num.FromU32U16.from_val_eq _
    have h4 : i4.val < 65536 := by scalar_tac
    step as ⟨sum1, hsum1⟩
    refine ih sum1 { it with i := it.i + 1 } (by dsimp only; omega) hlt hlen hmem ?_
    dsimp only
    rw [low_locator.lsum_take_succ log _ _ _ hlt, hsum1, hsum, h5, hi4,
      get_index log i3 (by simp; omega), hi3', getElem!_pos it.slice.val it.i hlt]

theorem direct_loop1 (n : Nat) (a : Slice Std.U16) (kn : Array Std.Usize 32#usize)
    (count : Std.Usize) (log : Table) (hc : count.val ≤ 32)
    (hmem : ∀ x ∈ kn.val.take count.val, x.val < 65536) (hal : a.val.length ≤ 65536)
    (it : IterMut Std.U16) (back : IterMut Std.U16 → IterMut Std.U16) (i : Std.Usize)
    (hi : i.val = it.i) (hn : a.val.length - it.i = n)
    (h : Writes a (fun j x => x.val = 65535 - lsum log (kn.val.take count.val) j % 65535) it
      back) :
    eval_direct_loop1 it back kn count log i ⦃ r =>
      Filled a (fun j x => x.val = 65535 - lsum log (kn.val.take count.val) j % 65535)
        (r.2 r.1).slice ⦄ := by
  induction n generalizing it back i with
  | zero =>
    unfold eval_direct_loop1
    step with next_mut.spec h as ⟨o, it1, nb, ho⟩
    cases o with
    | none =>
      obtain ⟨h1, rfl, h3⟩ := ho
      simp only [WP.spec_ok, h3]
      exact h.done h1
    | some x => exact absurd ho.1 (by omega)
  | succ n ih =>
    unfold eval_direct_loop1
    step with next_mut.spec h as ⟨o, it1, nb, ho⟩
    cases o with
    | none => exact absurd ho.1 (by omega)
    | some x =>
      obtain ⟨h1, rfl, h3, h4⟩ := ho
      simp only []
      have hkl : kn.val.length = 32 := by simp
      step as ⟨i1, hi1⟩
      obtain ⟨s, e, hs1, -⟩ := exists_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count }
          kn.to_slice (by show count.val ≤ kn.to_slice.val.length; rw [to_slice_val]; omega))
      have hs : s.val = kn.val.take count.val := by
        rw [hs1, to_slice_val, List.slice_zero_j]
      have e' : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)) kn { «end» := count } =
          .ok s := e
      rw [e]
      simp only [Std.bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      step with direct_inner _ s log i 0#u32 { slice := s, i := 0 } rfl rfl (Nat.zero_le _)
        (by rw [hs, List.length_take]; omega) (by rw [hs]; exact hmem) (by omega)
        (by simp [lsum]) as ⟨sum, hsum⟩
      rw [hs] at hsum
      simp only [engine.GF_MODULUS]
      simp only [lift, Std.bind_ok]
      generalize hi2 : core.convert.num.FromU32U16.from 65535#u16 = i2
      have h2 : i2.val = 65535 := by
        rw [← hi2]
        exact core.convert.num.FromU32U16.from_val_eq _
      step as ⟨i3, hi3⟩
      generalize hi4 : (UScalar.cast .U16 i3 : Std.U16) = i4
      have h3' : i3.val < 65535 := by
        rw [hi3, h2]
        exact Nat.mod_lt _ (by decide)
      have h4' : i4.val = i3.val := by
        rw [← hi4, UScalar.cast_val_eq]
        change _ % 2 ^ 16 = _
        exact Nat.mod_eq_of_lt (by omega)
      step as ⟨y, hy⟩
      refine ih it1 _ i1 (by omega) (by omega) (h4 y ?_)
      rw [← hi, ← hsum, hy, h4', hi3, h2]

/-- `rate_low::eval_direct` leaves the logarithms of the locator of the erased positions. -/
theorem eval_direct_ok (t : ExpLog) (ht : engine.tables.get_exp_log = .ok t)
    (hT : TableSpec t.exp t.log) (er : Slice Std.U16) (O : Std.Usize) (fl : Bits) (k : Nat)
    (hO : O.val ≤ 65536) (hk : k ≤ 16) (hl : er.val.length ≤ 32) (hn : er.val.length ≤ 2 ^ k) :
    ∃ r, eval_direct er O fl = .ok r ∧ r.val.length = er.val.length ∧
      LowLoc fl O.val er.val.length k r := by
  obtain ⟨c, hc, hcv, -⟩ := next_pow2_ok O hO
  have hel : (Slice.len er).val = er.val.length := by simp
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨⟨count, kn⟩, e1, hcount, hnd, hfs⟩ := exists_of_spec
    (low_locator.known_positions_loop.spec (Array.repeat 32#usize 0#usize) (Slice.len er) O c
      (flagsOf fl) 0#usize 0#usize (by omega) (Nat.zero_le _) (Nat.le_refl _) (by simp [klist])
      (by ext a; simp [klist, mem_known]))
  rw [hel] at hcount hfs
  dsimp only at hcount hnd hfs
  have hmem : ∀ x ∈ kn.val.take count.val, x.val < 65536 := by
    intro x hx
    have hm : x.val ∈ (klist kn.val count.val).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [hfs, mem_known] at hm
    omega
  obtain ⟨⟨im, bk⟩, e2, q5, q6⟩ := exists_of_spec (direct_loop1 _ er kn count t.log (by omega) hmem
    (by omega) { slice := er } (fun im => im) 0#usize rfl rfl (Writes.init _ _))
  refine ⟨(bk im).slice, ?_, q5, fun i hi => ?_⟩
  · unfold eval_direct
    refine bind_eq hc ?_
    refine bind_eq (x := (kn, count)) ?_ ?_
    · rw [direct_loop0 _ _ _ _ _ _ _ rfl]
      exact bind_eq e1 rfl
    refine bind_eq ht ?_
    refine bind_eq (x := ({ slice := er }, fun it => it.slice)) rfl ?_
    exact bind_eq e2 rfl
  · have hK : ∀ j ∈ known (flagsOf fl) O.val c.val er.val.length, j < 2 ^ k := by
      intro j hj
      rw [mem_known] at hj
      omega
    have hv := q6 i hi
    dsimp only at hv
    unfold sget
    rw [hv, low_locator.lsum_eq t.log _ _ _ hnd, hfs, ← hcv]
    exact low_locator.gx_neg_locator k hk t.exp t.log hT _ hK i (by omega) _
      (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (low_locator.direct_cast t.exp t.log hT _ i)

end low

end
end
end commonware_cryptography.reed_solomon.production
