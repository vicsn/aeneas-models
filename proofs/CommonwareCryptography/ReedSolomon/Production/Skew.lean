module
public import CommonwareCryptography.ReedSolomon.Production.ExpLog
public import CommonwareCryptography.ReedSolomon.Skew
public import CommonwareCryptography.ReedSolomon.Derivative

/-! # Production's skew table

`get_skew` returns the table that the model's `new_skew` returns. The invariants are those of
`Skew.lean`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.algebra commonware_cryptography.reed_solomon.scalar
open commonware_cryptography.reed_solomon.skew
@[expose] public section

theorem skew_loop0.spec (a : Slice Std.U16) (ha : a.val.length = 15) (it : IterMut Std.U16)
    (back : IterMut Std.U16 → IterMut Std.U16) (i : Std.Usize) (hi : i.val = it.i)
    (h : Writes a (fun j x => x.val = 2 * 2 ^ j) it back) :
    engine.tables.initialize_skew_loop0 it back i ⦃ r =>
      Filled a (fun j x => x.val = 2 * 2 ^ j) r.slice ⦄ := by
  unfold engine.tables.initialize_skew_loop0
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, _, h3, h4⟩ := ho
    simp only []
    step as ⟨i1, hi1⟩
    step as ⟨y, hy⟩
    refine skew_loop0.spec a ha it1 _ i1 (by omega) (h4 y ?_)
    rw [hy, shl_u16 _ (by omega), hi1, hi, pow_succ]
    omega
termination_by a.val.length - it.i
decreasing_by omega

theorem skew_loop1_loop0_loop0.spec (skew : SkewT) (temp_i : Std.U16)
    (step s j : Std.Usize) (a0 : SkewT) (m d t : Nat) (hmd : m + d < 15)
    (hstep : step.val = 2 * 2 ^ m) (hs : s.val = 2 * (2 ^ m * 2 ^ d))
    (ht : t ≤ 2 ^ d) (hj : j.val = idx m t) (hb : temp_i.val = 2 * 2 ^ d)
    (hinv : Upto m (2 ^ d + t) a0 skew) :
    engine.tables.initialize_skew_loop1_loop0_loop0 skew step temp_i s j ⦃ r =>
      Upto m (2 * 2 ^ d) a0 r ⦄ := by
  unfold engine.tables.initialize_skew_loop1_loop0_loop0
  have hA : 0 < 2 ^ m := by positivity
  have hD : 0 < 2 ^ d := by positivity
  have hAD : 2 ^ m * 2 ^ d ≤ 16384 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (show m + d ≤ 14 by omega)
  have hAt : 2 ^ m * t ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht
  have hj' := hj
  unfold idx at hj'
  split
  · rename_i hlt
    have hlt' : j.val < s.val := by scalar_tac
    have ht' : t < 2 ^ d := by
      by_contra hc
      have : t = 2 ^ d := by omega
      rw [this] at hj'
      omega
    have hAt1 : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht'
    rw [Nat.mul_add, Nat.mul_one] at hAt1
    have hjs : j.val + s.val < 65535 := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    have h3 : i3.val = idx m (2 ^ d + t) := by
      unfold idx
      rw [hi3, Nat.mul_add]
      omega
    have h4 : i4.val = 2 * (2 ^ d + t) := by
      rw [hi4, UScalar.val_xor, hi1, aget_index _ _ (by scalar_tac), hj,
        hinv.1 t (by omega), hb]
      have e : 2 ^ (d + 1) * 1 = 2 * 2 ^ d := by rw [pow_succ]; omega
      have := xor_disjoint (2 * t) 1 (d + 1) (by omega)
      rw [e] at this
      omega
    have h3lt : i3.val < 65535 := by omega
    refine skew_loop1_loop0_loop0.spec a temp_i step s j1 a0 m d (t + 1) hmd hstep hs
      ht' ?_ hb ?_
    · unfold idx
      rw [hj1, hj', hstep, Nat.mul_add]
      omega
    · constructor
      · intro q hq
        rw [ha, aget_set _ _ _ _ h3lt, h3]
        by_cases hq' : q = 2 ^ d + t
        · subst hq'
          simp only [ite_true]
          exact h4
        · have : idx m q ≠ idx m (2 ^ d + t) := fun e => hq' (idx_inj _ _ _ e)
          simp only [this, ite_false]
          exact hinv.1 q (by omega)
      · intro k hk
        rw [ha, aget_set _ _ _ _ h3lt, h3]
        simp only [hk (2 ^ d + t), ite_false]
        exact hinv.2 k hk
  · rename_i hge
    have hge' : ¬ j.val < s.val := by scalar_tac
    have : t = 2 ^ d := by
      by_contra hc
      have ht' : t < 2 ^ d := by omega
      have hAt1 : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht'
      rw [Nat.mul_add, Nat.mul_one] at hAt1
      omega
    rw [this] at hinv
    simp only [WP.spec_ok]
    rw [Nat.two_mul]
    exact hinv
termination_by s.val - j.val
decreasing_by scalar_decr_tac

theorem skew_loop1_loop0.spec (skew : SkewT) (basis : Basis)
    (it : core.iter.adapters.skip.Skip EnumIter) (m step : Std.Usize) (i0 : Nat)
    (a0 : SkewT) (d : Nat) (hm : m.val + d ≤ 15) (hat : EnumAt basis.to_slice i0 it.iter)
    (hi : i0 + it.n = m.val + d) (hstep : step.val = 2 * 2 ^ m.val)
    (hb : ∀ k, m.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val))
    (hinv : Upto m.val (2 ^ d) a0 skew) :
    engine.tables.initialize_skew_loop1_loop0 it skew m step ⦃ r =>
      Upto m.val (2 ^ (15 - m.val)) a0 r ⦄ := by
  unfold engine.tables.initialize_skew_loop1_loop0
  have hnb := numBits_ge
  have hA : 0 < 2 ^ m.val := by positivity
  have hlen : basis.to_slice.val.length = 15 := by simp [Array.to_slice]
  step with skip_next.spec hat as ⟨o, it1, h⟩
  by_cases hlt : m.val + d < 15
  · rw [hlen, hi, if_pos hlt] at h
    obtain ⟨⟨c, rfl, hc⟩, hat1, hn1⟩ := h
    simp only []
    step as ⟨i2, hi2⟩
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    have h3 : i3.val = 2 ^ m.val := by rw [hi3, shl_usize _ (by omega)]
    step as ⟨j, hj⟩
    have hs' : s.val = 2 * (2 ^ m.val * 2 ^ d) := by
      rw [hs, shl_usize _ (by omega), hi2, hc, pow_succ, pow_add]
      ring
    have hj' : j.val = idx m.val 0 := by
      unfold idx
      rw [hj, h3]
      simp
    have hbi : (basis.to_slice.val[m.val + d]!).val = 2 * 2 ^ d := by
      rw [to_slice_val]
      have := hb _ (by omega) hlt
      rw [Nat.add_sub_cancel_left] at this
      exact this
    step with skew_loop1_loop0_loop0.spec skew _ step s j a0 m.val d 0 (by omega)
      hstep hs' (by omega) hj' hbi (by simpa using hinv) as ⟨skew1, h1⟩
    exact skew_loop1_loop0.spec skew1 basis it1 m step (m.val + d + 1) a0 (d + 1) (by omega) hat1
      (by omega) hstep hb (by rw [pow_succ, Nat.mul_comm]; exact h1)
  · rw [hlen, hi, if_neg hlt] at h
    subst h
    have : d = 15 - m.val := by omega
    subst this
    simp only [WP.spec_ok]
    exact hinv
termination_by 15 - d
decreasing_by omega

theorem skew_loop1_loop1.spec (iter : core.ops.range.Range Std.Usize) (exp log : Table)
    (temp : Basis) (m : Std.Usize) (h : TableSpec exp log) (hmi : m.val < iter.start.val)
    (hi : iter.start.val ≤ 15) (he : iter.end.val = 15) (hm : aget temp m.val = 65535)
    (htodo : ∀ k, iter.start.val ≤ k → k < 15 → aget temp k = 2 * 2 ^ (k - m.val))
    (hdone : ∀ k, m.val < k → k < iter.start.val → aget temp k = 2 * 2 ^ (k - (m.val + 1))) :
    engine.tables.initialize_skew_loop1_loop1 iter exp log temp m ⦃ r =>
      ∀ k, m.val < k → k < 15 → aget r k = 2 * 2 ^ (k - (m.val + 1)) ⦄ := by
  unfold engine.tables.initialize_skew_loop1_loop1
  step as ⟨o, iter1, ho, hend⟩
  by_cases hlt' : iter.start.val < iter.end.val
  · simp only [hlt', ite_true] at ho
    obtain ⟨rfl, h1⟩ := ho
    have hlt : iter.start.val < 15 := by omega
    obtain ⟨e, he'⟩ : ∃ e, iter.start.val - m.val = e + 1 :=
      ⟨iter.start.val - m.val - 1, by omega⟩
    have hP : 2 ^ e ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.reducePow] at hP
    simp only []
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨sum, hsum⟩
    step as ⟨i7, hi7⟩
    step as ⟨a, ha⟩
    refine skew_loop1_loop1.spec iter1 exp log a m h (by omega) (by omega) (by rw [hend, he])
      ?_ ?_ ?_
    · rw [ha, aget_set _ _ _ _ hlt]
      have : m.val ≠ iter.start.val := by omega
      simp only [this, ite_false]
      exact hm
    · intro k hk1 hk2
      rw [ha, aget_set _ _ _ _ hlt]
      have : k ≠ iter.start.val := by omega
      simp only [this, ite_false]
      exact htodo k (by omega) hk2
    · intro k hk1 hk2
      rw [ha, aget_set _ _ _ _ hlt]
      by_cases hk' : k = iter.start.val
      · simp only [hk', ite_true]
        have h2 : i2.val = 2 * (2 * 2 ^ e) := by
          rw [hi2, aget_index _ _ (by scalar_tac), htodo _ (Nat.le_refl _) hlt, he', pow_succ]
          omega
        have h3 : i3.val = 2 * (2 * 2 ^ e) + 1 := by
          rw [hi3, UScalar.val_xor, h2]
          exact xor_one_even _
        have h5 : i5.val = tables.get log (2 * (2 * 2 ^ e) + 1) := by
          rw [hi5, get_index _ _ (by scalar_tac), hi4, U16.cast_Usize_val_eq, h3]
        have h6 : i6.val = 65535 := by rw [hi6, aget_index _ _ (by scalar_tac), hm]
        have : iter.start.val - (m.val + 1) = e := by omega
        rw [this, hi7, fmul_congr _ sum.val i5.val (by rw [hsum, h6]; omega), h5,
          fmul_log exp log h _ _ (by omega) (by omega), h2, ← xor_one_even,
          gmul_xor_one _ (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      · simp only [hk', ite_false]
        exact hdone k hk1 (by omega)
  · simp only [hlt', ite_false] at ho
    obtain ⟨rfl, _⟩ := ho
    simp only [WP.spec_ok]
    intro k hk1 hk2
    exact hdone k hk1 (by omega)
termination_by 15 - iter.start.val
decreasing_by omega

theorem skew_loop1.spec (i : Std.Usize) (hi15 : i.val = 15)
    (iter : core.ops.range.Range Std.Usize) (exp log : Table) (skew : SkewT) (temp : Basis)
    (a0 : SkewT) (h : TableSpec exp log) (he : iter.end.val = 15) (hm : iter.start.val ≤ 15)
    (hb : ∀ k, iter.start.val ≤ k → k < 15 → aget temp k = 2 * 2 ^ (k - iter.start.val))
    (hdone : ∀ n < iter.start.val, Layer n skew)
    (hframe : ∀ k, (∀ n q, n < 15 → k ≠ idx n q) → aget skew k = aget a0 k) :
    engine.tables.initialize_skew_loop1 i iter exp log skew temp ⦃ r =>
      (∀ n < 15, Layer n r) ∧
      ∀ k, (∀ n q, n < 15 → k ≠ idx n q) → aget r k = aget a0 k ⦄ := by
  unfold engine.tables.initialize_skew_loop1
  have hnb := numBits_ge
  step as ⟨o, iter1, ho, hend⟩
  by_cases hlt' : iter.start.val < iter.end.val
  · simp only [hlt', ite_true] at ho
    obtain ⟨rfl, hs1⟩ := ho
    have hlt : iter.start.val < 15 := by omega
    generalize hme : iter.start = m at *
    have hA : 0 < 2 ^ m.val := by positivity
    have hA' : 2 ^ m.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.reducePow] at hA'
    simp only []
    step as ⟨i1, hi1⟩
    step as ⟨step, hstep⟩
    step as ⟨i2, hi2⟩
    have h1 : i2.val = 2 ^ m.val := by rw [hi2, shl_usize _ (by omega)]
    step as ⟨i3, hi3⟩
    have h2lt : i3.val < 65535 := by omega
    step as ⟨a, ha⟩
    have h2 : i3.val = idx m.val 0 := by
      unfold idx
      rw [hi3, h1]
      simp
    simp only [lift, bind_ok, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.copied.default_eq,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,
      core.iter.traits.iterator.Iterator.skip.trait_default,
      core.iter.traits.iterator.Iterator.skip.default]
    step with skew_loop1_loop0.spec a temp
      { iter := { iter := ⟨{ slice := temp.to_slice, i := 0 }⟩, count := 0#usize }, n := m.val }
      m step 0 skew 0 (by omega) (EnumAt.init _) (by simp) (by
        rw [hstep, shl_usize _ (by omega), hi1, pow_succ]
        omega) hb (by
        constructor
        · intro q hq
          have : q = 0 := by simpa using hq
          subst this
          rw [ha, aget_set _ _ _ _ h2lt, h2]
          simp
        · intro k hk
          rw [ha, aget_set _ _ _ _ h2lt, h2]
          simp only [hk 0, ite_false]) as ⟨skew1, h1'⟩
    simp only [engine.GF_MODULUS]
    step as ⟨i5, hi5⟩
    have h0 : i5.val = 2 := by
      rw [hi5, aget_index _ _ (by scalar_tac), hb _ (Nat.le_refl _) hlt, Nat.sub_self]
      rfl
    have h3 : (i5 ^^^ 1#u16).val = 3 := by
      rw [UScalar.val_xor, h0]
      rfl
    step as ⟨i8, hi8⟩
    step as ⟨product, hp⟩
    have hp' : product.val = 1 := by
      rw [hp, hi8, get_index _ _ (by scalar_tac), U16.cast_Usize_val_eq, h3, h0,
        fmul_log exp log h _ _ (by decide) (by decide)]
      exact gmul_xor_one 2 (by decide)
    step as ⟨i11, hi11⟩
    have h5 : i11.val = 0 := by
      rw [hi11, get_index _ _ (by scalar_tac), U16.cast_Usize_val_eq, hp', log_one exp log h]
    step as ⟨i12, hi12⟩
    step as ⟨b, hb'⟩
    step as ⟨i13, hi13⟩
    step with skew_loop1_loop1.spec { start := i13, «end» := i } exp log b m h (by simp only; omega)
      (by simp only; omega) hi15 (by
        rw [hb', aget_set _ _ _ _ hlt]
        simp only [ite_true]
        scalar_tac) (by
        intro k hk1 hk2
        simp only at hk1
        rw [hb', aget_set _ _ _ _ hlt]
        have : k ≠ m.val := by omega
        simp only [this, ite_false]
        exact hb k (by omega) hk2) (by
        intro k hk1 hk2
        simp only at hk2
        omega) as ⟨temp1, ht1⟩
    refine skew_loop1.spec i hi15 iter1 exp log skew1 temp1 a0 h (by rw [hend, he]) (by omega)
      ?_ ?_ ?_
    · rw [hs1]
      intro k hk1 hk2
      exact ht1 k (by omega) hk2
    · rw [hs1]
      intro n hn
      by_cases hn' : n = m.val
      · subst hn'
        exact h1'.1
      · intro q hq
        rw [h1'.2 _ (fun q' => idx_ne n m.val q q' hn')]
        exact hdone n (by omega) q hq
    · intro k hk
      rw [h1'.2 k (fun q => hk m.val q hlt)]
      exact hframe k hk
  · simp only [hlt', ite_false] at ho
    obtain ⟨rfl, _⟩ := ho
    simp only [WP.spec_ok]
    exact ⟨fun n hn => hdone n (by omega), hframe⟩
termination_by 15 - iter.start.val
decreasing_by omega

theorem skew_loop2.spec (a : Slice Std.U16) (log : Table) (it : IterMut Std.U16)
    (back : IterMut Std.U16 → IterMut Std.U16)
    (h : Writes a (fun j x => x.val = tables.get log (a.val[j]!).val) it back) :
    engine.tables.initialize_skew_loop2 it back log ⦃ r =>
      Filled a (fun j x => x.val = tables.get log (a.val[j]!).val) r.slice ⦄ := by
  unfold engine.tables.initialize_skew_loop2
  step with next_mut.spec h as ⟨o, it1, nb, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, rfl, h3⟩ := ho
    simp only [WP.spec_ok, h3]
    exact h.done h1
  | some x =>
    obtain ⟨h1, rfl, h3, h4⟩ := ho
    simp only []
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    refine skew_loop2.spec a log it1 _ (h4 y ?_)
    rw [hy, get_index _ _ (by scalar_tac), hi, U16.cast_Usize_val_eq]
termination_by a.val.length - it.i
decreasing_by omega

/-- What the skew table holds: entry `idx m q` is the logarithm of `2 q`. Every entry is one of
these, so this determines the table. -/
def SkewSpec (log : Table) (a : SkewT) : Prop :=
  ∀ m ≤ 15, ∀ q < 2 ^ (15 - m), aget a (idx m q) = tables.get log (2 * q)

theorem initialize_skew.spec (t : engine.tables.ExpLog)
    (ht : engine.tables.get_exp_log = .ok t) (h : TableSpec t.exp t.log) :
    engine.tables.initialize_skew ⦃ r => SkewSpec t.log r ⦄ := by
  unfold engine.tables.initialize_skew
  simp only [ht, bind_ok, Array.to_slice_mut, core.slice.Slice.iter_mut, lift, engine.GF_BITS]
  have h0 := aget_repeat 65535#usize
  generalize Array.repeat 65535#usize 0#u16 = a at *
  generalize Array.repeat 15#usize 0#u16 = temp
  step with skew_loop0.spec temp.to_slice (by simp [Array.to_slice]) _ _ 0#usize rfl
    (Writes.init _ _) as ⟨b, hb⟩
  step as ⟨i, hi⟩
  have hi15 : i.val = 15 := by simpa using hi
  step with skew_loop1.spec i hi15 { start := 0#usize, «end» := i } t.exp t.log a
    (Array.from_slice temp b.slice) a h hi15 (by simp) (by
      intro k _ hk
      unfold aget
      rw [from_slice_val _ _ (by rw [hb.1]; simp [Array.to_slice])]
      exact hb.2 k (by simpa [Array.to_slice] using hk)) (by simp) (fun _ _ => rfl)
    as ⟨skew1, hl, hf⟩
  step with skew_loop2.spec skew1.to_slice t.log _ _ (Writes.init _ _) as ⟨b1, hb1⟩
  intro m hm q hq
  have hk := idx_lt m q hm hq
  unfold aget
  rw [from_slice_val _ _ (by rw [hb1.1]; simp [Array.to_slice]),
    hb1.2 _ (by simpa [Array.to_slice] using hk), to_slice_val]
  show tables.get t.log (aget skew1 _) = _
  congr 1
  by_cases hm' : m = 15
  · subst hm'
    have : q = 0 := by simpa using hq
    subst this
    have e : idx 15 0 = 32767 := by decide
    rw [e, hf 32767 (fun n q hn => by rw [← e]; exact idx_ne 15 n 0 q (by omega)), h0]
  · exact hl m (by omega) q hq

/-- Every entry of the skew table belongs to a layer. -/
theorem idx_surj (k : Nat) (hk : k < 65535) : ∃ m ≤ 15, ∃ q < 2 ^ (15 - m), k = idx m q := by
  obtain ⟨m, r, h⟩ := derivative.exists_odd_part (k + 1) (by omega)
  have hA : 0 < 2 ^ m := by positivity
  have hm : m ≤ 15 := by
    by_contra hc
    have h1 : 2 ^ 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ m * 1 ≤ 2 ^ m * (2 * r + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : 2 ^ m * 2 ^ (15 - m) = 32768 := by
    rw [← pow_add, show m + (15 - m) = 15 by omega]
    rfl
  have e2 : 2 ^ m * (2 * r + 1) = 2 * (2 ^ m * r) + 2 ^ m := by ring
  refine ⟨m, hm, r, ?_, ?_⟩
  · by_contra hc
    have h1 : 2 ^ m * 2 ^ (15 - m) ≤ 2 ^ m * r := Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold idx
    omega

theorem SkewSpec.unique {log : Table} {a b : SkewT} (ha : SkewSpec log a) (hb : SkewSpec log b) :
    a = b := by
  apply table_ext
  intro k hk
  obtain ⟨m, hm, q, hq, rfl⟩ := idx_surj k hk
  exact (ha m hm q hq).trans (hb m hm q hq).symm

/-- Production's skew table is the model's. -/
theorem get_skew_eq (t : engine.tables.ExpLog) (ht : engine.tables.get_exp_log = .ok t) :
    ∃ skew : SkewT, engine.tables.get_skew = .ok skew ∧
      formal.environment.model.tables.new_skew t.exp t.log = .ok skew ∧ SkewSpec t.log skew := by
  obtain ⟨t', h1, _, h⟩ := get_exp_log_eq
  have : t' = t := by
    rw [ht] at h1
    simpa using h1.symm
  subst this
  obtain ⟨a, ha, hsa⟩ := exists_of_spec (initialize_skew.spec t' ht h)
  obtain ⟨b, hb, hsb⟩ := exists_of_spec (new_skew.spec t'.exp t'.log h)
  have : b = a := SkewSpec.unique hsb hsa
  subst this
  refine ⟨b, ?_, hb, hsb⟩
  unfold engine.tables.get_skew engine.tables.get_skew.SKEW
  exact ha

end
end commonware_cryptography.reed_solomon.production
