module
public import CommonwareCryptography.ReedSolomon.Production.Iter

/-! # Production's logarithm tables

`get_exp_log` returns the tables that the model's `new_exp_log` returns. Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
@[expose] public section

theorem exp_log_loop0.spec (iter : core.ops.range.Range Std.U16) (exp : Table)
    (state : Std.Usize) (he : iter.end.val = 65535) (hle : iter.start.val ≤ 65535)
    (hs : state.val = pw iter.start.val) (hinv : ∀ j < iter.start.val, get exp (pw j) = j) :
    engine.tables.initialize_exp_log_loop0 iter exp state ⦃ r =>
      ∀ j < 65535, get r (pw j) = j ⦄ := by
  unfold engine.tables.initialize_exp_log_loop0
  have hnb := numBits_ge
  have hst : state.val < 65536 := by rw [hs]; exact pw_lt _
  step as ⟨o, iter1, h, hend⟩
  by_cases hlt : iter.start.val < iter.end.val
  · simp only [hlt, ite_true] at h
    obtain ⟨rfl, h1⟩ := h
    simp only []
    step as ⟨x, back, hx, hback⟩
    step as ⟨state1, hstate1⟩
    have hs1 := shift_val state state1 hst hstate1
    have hinv' : ∀ j < iter1.start.val, get (back iter.start) (pw j) = j := by
      intro j hj
      rw [hback, get_set _ _ _ _ hst]
      by_cases h : j = iter.start.val
      · subst h; simp [hs]
      · have : pw j ≠ state.val := by
          rw [hs]; intro e; exact h (pw_inj _ _ (by omega) (by omega) e)
        simp only [this, ite_false]
        exact hinv j (by omega)
    have hnext : pw (iter.start.val + 1) = tx state.val := by
      rw [pw, Function.iterate_succ_apply', ← pw, ← hs]
    split
    · rename_i hge
      have hge' : 65536 ≤ 2 * state.val := by
        have : engine.GF_ORDER.val ≤ state1.val := by scalar_tac
        simp [engine.GF_ORDER] at this
        omega
      step as ⟨state2, hstate2⟩
      exact exp_log_loop0.spec iter1 _ state2 (by rw [hend, he]) (by omega) (by
        rw [hstate2, UScalar.val_xor, hs1, h1, hnext, tx_rust _ hst]
        simp [hge', engine.GF_POLYNOMIAL]) hinv'
    · rename_i hge
      have hge' : ¬ 65536 ≤ 2 * state.val := by
        have : ¬ engine.GF_ORDER.val ≤ state1.val := by scalar_tac
        simp [engine.GF_ORDER] at this
        omega
      exact exp_log_loop0.spec iter1 _ state1 (by rw [hend, he]) (by omega) (by
        rw [hs1, h1, hnext, tx_rust _ hst]
        simp [hge']) hinv'
  · simp only [hlt, ite_false] at h
    obtain ⟨rfl, _⟩ := h
    simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by omega)
termination_by 65535 - iter.start.val
decreasing_by all_goals omega

theorem exp_log_loop1_loop0.spec (iter : core.ops.range.Range Std.Usize) (log : Table)
    (basis : Std.U16) (width : Std.Usize) (n : Nat) (hn : n < 16) (hw : width.val = 2 ^ n)
    (hb : basis.val = cantor[n]!) (he : iter.end = width) (hj : iter.start.val ≤ width.val)
    (hinv : ∀ k < width.val + iter.start.val, get log k = cpoly k (n + 1)) :
    engine.tables.initialize_exp_log_loop1_loop0 iter log basis width ⦃ r =>
      ∀ k < 2 ^ (n + 1), get r k = cpoly k (n + 1) ⦄ := by
  unfold engine.tables.initialize_exp_log_loop1_loop0
  have hw' : width.val ≤ 32768 := by
    rw [hw]; exact Nat.pow_le_pow_right (by decide) (by omega) |>.trans (by decide : 2 ^ 15 ≤ 32768)
  step as ⟨o, iter1, h, hend⟩
  by_cases hlt : iter.start.val < iter.end.val
  · simp only [hlt, ite_true] at h
    obtain ⟨rfl, h1⟩ := h
    have hjw : iter.start.val < width.val := by rw [← he]; exact hlt
    simp only []
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨log1, hlog1⟩
    refine exp_log_loop1_loop0.spec iter1 log1 basis width n hn hw hb (by rw [hend, he])
      (by omega) ?_
    intro k hk
    rw [hlog1, get_set _ _ _ _ (by omega)]
    by_cases h : k = i1.val
    · have hiv : i.val = cpoly iter.start.val n := by
        rw [hi, get_index _ _ (by scalar_tac), hinv _ (by omega)]
        exact xsum_of_lt _ _ _ _ (by omega) (by omega)
      simp only [h, ite_true]
      rw [hi2, UScalar.val_xor, hiv, hb, hi1, hw]
      exact (xsum_add_two_pow _ _ _ (by omega)).symm
    · simp only [h, ite_false]
      exact hinv k (by omega)
  · simp only [hlt, ite_false] at h
    obtain ⟨rfl, _⟩ := h
    simp only [WP.spec_ok]
    intro k hk
    rw [he] at hlt
    exact hinv k (by rw [pow_succ] at hk; omega)
termination_by width.val - iter.start.val
decreasing_by omega

theorem cantor_slice (i : Nat) (hi : i < 16) :
    ((engine.CANTOR_BASIS.to_slice).val[i]!).val = cantor[i]! := by
  rw [← cantor_basis_get i hi]
  simp [Array.to_slice]

theorem exp_log_loop1.spec (t : core.iter.adapters.take.Take EnumIter) (log : Table) (i : Nat)
    (hat : EnumAt engine.CANTOR_BASIS.to_slice i t.iter) (hi : i ≤ 16) (hn : t.n.val = 16 - i)
    (hinv : ∀ k < 2 ^ i, get log k = cpoly k i) :
    engine.tables.initialize_exp_log_loop1 t log ⦃ r => ∀ k < 65536, get r k = toPoly k ⦄ := by
  unfold engine.tables.initialize_exp_log_loop1
  have hnb := numBits_ge
  have hsz := usize_size_ge
  have hlen : engine.CANTOR_BASIS.to_slice.val.length = 16 := by simp [Array.to_slice]
  step with take_next.spec hat as ⟨o, t1, h⟩
  by_cases hlt : i < 16
  · rw [hlen, if_pos ⟨by omega, hlt⟩] at h
    obtain ⟨⟨c, rfl, hc⟩, hat1, hn1⟩ := h
    simp only []
    step as ⟨width, hwidth⟩
    have hw : width.val = 2 ^ i := by
      rw [hwidth, hc, Nat.shiftLeft_eq, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      have : 2 ^ i ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    step with exp_log_loop1_loop0.spec { start := 0#usize, «end» := width } log _ width i hlt hw
      (cantor_slice i hlt) rfl (by simp) (by
        intro k hk
        rw [hinv k (by simpa [hw] using hk)]
        exact (xsum_of_lt _ _ _ _ (by simpa [hw] using hk) (by omega)).symm) as ⟨log1, hlog1⟩
    exact exp_log_loop1.spec t1 log1 (i + 1) hat1 (by omega) (by omega) hlog1
  · rw [if_neg (by omega)] at h
    subst h
    have : i = 16 := by omega
    subst this
    simp only [WP.spec_ok]
    exact hinv
termination_by 16 - i
decreasing_by omega

theorem exp_log_loop2.spec (a : Slice Std.U16) (exp : Table) (it : IterMut Std.U16)
    (back : IterMut Std.U16 → IterMut Std.U16)
    (h : Writes a (fun j x => x.val = get exp (a.val[j]!).val) it back) :
    engine.tables.initialize_exp_log_loop2 it back exp ⦃ r =>
      Filled a (fun j x => x.val = get exp (a.val[j]!).val) r.slice ⦄ := by
  unfold engine.tables.initialize_exp_log_loop2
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
    refine exp_log_loop2.spec a exp it1 _ (h4 y ?_)
    rw [hy, get_index _ _ (by scalar_tac), hi, U16.cast_Usize_val_eq]
termination_by a.val.length - it.i
decreasing_by omega

theorem exp_log_loop3.spec (exp log : Table) (e : EnumIter) (i : Nat)
    (hat : EnumAt log.to_slice i e) (hi : i ≤ 65536)
    (hinj : ∀ a b, a < 65536 → b < 65536 → get log a = get log b → a = b)
    (hinv : ∀ k < i, get exp (get log k) = k) :
    engine.tables.initialize_exp_log_loop3 exp e ⦃ r => ∀ k < 65536, get r (get log k) = k ⦄ := by
  unfold engine.tables.initialize_exp_log_loop3
  have hlen : log.to_slice.val.length = 65536 := by simp [Array.to_slice]
  step with enum_next.spec hat as ⟨o, e1, h⟩
  by_cases hlt : i < 65536
  · rw [hlen, if_pos hlt] at h
    obtain ⟨⟨c, rfl, hc⟩, hat1⟩ := h
    simp only []
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have h1 : i1.val = get log i := by
      rw [hi1, U16.cast_Usize_val_eq, to_slice_val]
      rfl
    step as ⟨exp1, hexp1⟩
    refine exp_log_loop3.spec exp1 log e1 (i + 1) hat1 (by omega) hinj ?_
    intro k hk
    rw [hexp1, get_set _ _ _ _ (by rw [h1]; exact get_lt _ _), h1]
    by_cases h : k = i
    · subst h
      simp only [ite_true]
      rw [hi2, UScalar.cast_val_eq, hc]
      exact Nat.mod_eq_of_lt hlt
    · have : get log k ≠ get log i := fun e => h (hinj _ _ (by omega) hlt e)
      simp only [this, ite_false]
      exact hinv k (by omega)
  · rw [hlen, if_neg hlt] at h
    subst h
    simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by omega)
termination_by 65536 - i
decreasing_by omega

theorem initialize_exp_log.spec :
    engine.tables.initialize_exp_log ⦃ t => TableSpec t.exp t.log ⦄ := by
  unfold engine.tables.initialize_exp_log
  simp only []
  generalize Array.repeat 65536#usize 0#u16 = a
  step with exp_log_loop0.spec { start := 0#u16, «end» := engine.GF_MODULUS } a 1#usize
    (by simp [engine.GF_MODULUS]) (by simp) (by simp [pw]) (by simp) as ⟨d0, hd0⟩
  step as ⟨d, hd⟩
  have hdl : IsDlog d := by
    rw [hd]
    constructor
    · intro j hj
      rw [get_set _ _ _ _ (by simp)]
      have := pw_ne_zero j
      simp [this]; exact hd0 j hj
    · rw [get_set _ _ _ _ (by simp)]
      simp [engine.GF_MODULUS]
  step as ⟨log, hlog⟩
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.copied.default_eq,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default]
  step with exp_log_loop1.spec
    { iter := { iter := ⟨{ slice := engine.CANTOR_BASIS.to_slice, i := 0 }⟩, count := 0#usize },
      n := engine.GF_BITS } log 0 (EnumAt.init _) (by simp) (by simp [engine.GF_BITS]) (by
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    rw [hlog, get_set _ _ _ _ (by simp)]
    simp [xsum]) as ⟨log1, hlog1⟩
  simp only [Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
  step with exp_log_loop2.spec log1.to_slice d _ _ (Writes.init _ _) as ⟨b, hb⟩
  generalize hl : Array.from_slice log1 b.slice = l
  have hl' : ∀ k < 65536, get l k = get d (toPoly k) := by
    intro k hk
    have e : l.val = b.slice.val := by
      rw [← hl]
      exact from_slice_val _ _ (by rw [hb.1]; simp [Array.to_slice])
    show (l.val[k]!).val = _
    rw [e, hb.2 k (by simpa [Array.to_slice] using hk), to_slice_val, ← hlog1 k hk]
    rfl
  step with exp_log_loop3.spec d l _ 0 (EnumAt.init _) (by simp) (dlog_inj d l hdl hl') (by simp)
    as ⟨e, he⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  refine TableSpec.of d l e r hdl hl' he ?_
  intro n
  rw [hr, get_set _ _ _ _ (by simp [engine.GF_MODULUS])]
  simp [engine.GF_MODULUS, hi2, tables.get]

theorem get_exp_log.spec : engine.tables.get_exp_log ⦃ t => TableSpec t.exp t.log ⦄ := by
  unfold engine.tables.get_exp_log engine.tables.get_exp_log.EXP_LOG
  exact initialize_exp_log.spec

/-- Production's tables, which are the model's. -/
theorem get_exp_log_eq : ∃ t : engine.tables.ExpLog,
    engine.tables.get_exp_log = .ok t ∧
    formal.environment.model.tables.new_exp_log = .ok t ∧ TableSpec t.exp t.log := by
  obtain ⟨t, h1, h2⟩ := exists_of_spec get_exp_log.spec
  obtain ⟨t', h1', h2'⟩ := exists_of_spec field.tables.spec
  obtain ⟨e1, e2⟩ := h2.unique h2'
  have : t = t' := by
    cases t; cases t'
    simp only at e1 e2
    rw [e1, e2]
  subst this
  exact ⟨t, h1, h1', h2⟩

end
end commonware_cryptography.reed_solomon.production
