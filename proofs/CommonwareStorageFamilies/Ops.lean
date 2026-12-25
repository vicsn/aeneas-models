import LawfulCheck.Check
import LawfulCheck.Result
import CommonwareStorageFamilies.Gen.Funs
import CommonwareStorageFamilies.Sizes

/-! # What the integer operations of the MMR and the MMB return

Each lemma gives the value of an operation that does not overflow. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open commonware_storage

namespace families

theorem pow_lt {k n : Nat} (h : k < n) : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
theorem pow_le {k n : Nat} (h : k ≤ n) : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
theorem pow_succ2 (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
theorem pow_pos2 (k : Nat) : 0 < 2 ^ k := by positivity

theorem ex_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem shl {ty} (a : U64) (h : UScalar ty) (hh : h.val < 64) (hv : a.val * 2 ^ h.val < 2 ^ 64) :
    ∃ v : U64, a <<< h = ok v ∧ v.val = a.val * 2 ^ h.val := by
  obtain ⟨v, e, hv1, _⟩ := ex_of_spec (U64.ShiftLeft_spec a h hh)
  refine ⟨v, e, ?_⟩
  rw [hv1, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hv)

theorem shr {ty} (a : U64) (h : UScalar ty) (hh : h.val < 64) :
    ∃ v : U64, a >>> h = ok v ∧ v.val = a.val / 2 ^ h.val := by
  obtain ⟨v, e, hv1, _⟩ := ex_of_spec (U64.ShiftRight_spec a h hh)
  exact ⟨v, e, by rw [hv1, Nat.shiftRight_eq_div_pow]⟩

theorem shr_one (a : U64) : ∃ v : U64, a >>> 1#i32 = ok v ∧ v.val = a.val / 2 := by
  obtain ⟨v, e, hv1, _⟩ := ex_of_spec (U64.ShiftRight_IScalar_spec a 1#i32 (by simp) (by simp))
  refine ⟨v, e, ?_⟩
  rw [hv1]; simp [IScalar.toNat, Nat.shiftRight_eq_div_pow]

theorem add {ty} (a b : UScalar ty) (h : a.val + b.val ≤ UScalar.max ty) :
    ∃ v, a + b = ok v ∧ v.val = a.val + b.val := ex_of_spec (UScalar.add_spec h)

theorem sub {ty} (a b : UScalar ty) (h : b.val ≤ a.val) :
    ∃ v, a - b = ok v ∧ v.val = a.val - b.val := by
  obtain ⟨v, e, hv⟩ := ex_of_spec (UScalar.sub_spec h)
  exact ⟨v, e, by omega⟩

theorem mul {ty} (a b : UScalar ty) (h : a.val * b.val ≤ UScalar.max ty) :
    ∃ v, a * b = ok v ∧ v.val = a.val * b.val := ex_of_spec (UScalar.mul_spec h)

theorem half (a : U64) : ∃ v, a / 2#u64 = ok v ∧ v.val = a.val / 2 := by
  obtain ⟨v, e, hv⟩ := UScalar.div_spec a (y := 2#u64) (by simp)
  exact ⟨v, e, by simpa using hv⟩

theorem max64 : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max, U64.max, U64.numBits]
theorem max32 : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [UScalar.max, U32.max, U32.numBits]

theorem mk32 (n : Nat) (h : n ≤ 64) : ∃ v : U32, UScalar.tryMk .U32 n = ok v ∧ v.val = n := by
  have hb : UScalar.check_bounds .U32 n = true := by
    simp [UScalar.check_bounds]; omega
  refine ⟨UScalar.ofNatCore n (UScalar.check_bounds_imp_inBounds hb), ?_, ?_⟩
  · have : n < 4294967296 := by omega
    simp [UScalar.tryMk, UScalar.tryMkOpt, hb, Result.ofOption, this]
  · simp

theorem ilog2 (a : U64) (h : 0 < a.val) :
    ∃ v, core.num.U64.ilog2 a = ok v ∧ v.val = a.val.log2 := by
  have hl : a.val.log2 < 64 := (Nat.log2_lt (by omega)).mpr (by scalar_tac)
  obtain ⟨v, e, hv⟩ := mk32 a.val.log2 (by omega)
  exact ⟨v, by unfold core.num.U64.ilog2; simp only [show ¬ a.val = 0 by omega, reduceIte, e], hv⟩

theorem count_ones (a : U64) : ∃ v, core.num.U64.count_ones a = ok v ∧ v.val = ones a.val := by
  obtain ⟨v, e, hv⟩ := mk32 (ones a.val) (by
    unfold ones; exact (List.countP_le_length).trans (by simp))
  exact ⟨v, by unfold core.num.U64.count_ones; exact e, hv⟩

/-- The first index that satisfies `f`. -/
theorem find_range {f : Nat → Bool} {k n : Nat} (hk : k < n) (hf : f k = true)
    (hl : ∀ i < k, f i = false) : (List.range n).find? f = some k := by
  rw [List.find?_range_eq_some]
  exact ⟨hf, by simpa using hk, fun i hi => by simp [hl i hi]⟩

theorem trailing_zeros_pow (a : U64) (k : Nat) (hk : k < 64) (ha : a.val = 2 ^ k) :
    ∃ v, core.num.U64.trailing_zeros a = ok v ∧ v.val = k := by
  obtain ⟨v, e, hv⟩ := mk32 k (by omega)
  refine ⟨v, ?_, hv⟩
  unfold core.num.U64.trailing_zeros
  rw [find_range hk (by rw [ha]; simp) (fun i hi => by
    rw [ha, Nat.testBit_two_pow]; simp; omega)]
  exact e

theorem trailing_ones_pow (a : U64) (k : Nat) (hk : k < 64) (ha : a.val = 2 ^ k - 1) :
    ∃ v, core.num.U64.trailing_ones a = ok v ∧ v.val = k := by
  obtain ⟨v, e, hv⟩ := mk32 k (by omega)
  refine ⟨v, ?_, hv⟩
  unfold core.num.U64.trailing_ones
  rw [find_range hk (by rw [ha, Nat.testBit_two_pow_sub_one]; simp) (fun i hi => by
    rw [ha, Nat.testBit_two_pow_sub_one]; simp; omega)]
  exact e

@[simp] theorem cast32_64 (a : U32) : (UScalar.cast .U64 a).val = a.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; scalar_tac

theorem cast64_32 (a : U64) (h : a.val < 2 ^ 32) : (UScalar.cast .U32 a).val = a.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h)

theorem ne_zero32 {h : U32} (h0 : ¬ h = 0#u32) : h.val ≠ 0 := by
  intro e; apply h0; scalar_tac

theorem cmp_lt (a b : U64) :
    core.cmp.Ordering.is_lt (core.cmp.impls.OrdU64.cmp a b) = ok (decide (a.val < b.val)) := by
  simp only [core.cmp.Ordering.is_lt, core.cmp.impls.OrdU64.cmp]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h <;> simp [compare, compareOfLessAndEq, h] <;> (try split_ifs) <;> simp_all <;> omega

theorem cmp_ge (a b : U64) :
    core.cmp.Ordering.is_ge (core.cmp.impls.OrdU64.cmp a b) = ok (decide (b.val ≤ a.val)) := by
  simp only [core.cmp.Ordering.is_ge, core.cmp.impls.OrdU64.cmp]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h <;> simp [compare, compareOfLessAndEq, h] <;> (try split_ifs) <;> simp_all <;> omega

theorem wrapping_pred (a : U32) (h : 1 ≤ a.val) :
    (core.num.U32.wrapping_sub a 1#u32).val = a.val - 1 := by
  rw [core.num.U32.wrapping_sub_val_eq]
  have h1 : UScalar.size .U32 = 4294967296 := by
    simp [UScalar.size, U32.size, U32.numBits]
  have h2 : a.val < 4294967296 := by scalar_tac
  have h3 : (1#u32).val = 1 := rfl
  rw [h1, h3]; omega

theorem checked_add_pow (a h : Nat) (s w : U64) (hs : s.val = a) (hw : w.val = 2 ^ h)
    (hb : a + 2 ^ h < 2 ^ 64) : ∃ v : U64, U64.checked_add s w = some v ∧ v.val = a + 2 ^ h := by
  have hm := core.num.checked_add_UScalar_bv_spec s w
  unfold U64.checked_add
  split at hm
  · rename_i z hz; exact ⟨z, hz, by have := hm.2.1; omega⟩
  · exfalso
    have : s.val + w.val ≤ U64.max := by simp [U64.max, U64.numBits]; omega
    simp at hm; omega

/-- `tiles` accepts an iterator of which every step keeps an invariant of the peaks left, the iterator
and the location reached, and which ends at the last leaf. -/
theorem tiles_spec {I T A : Type} (it : core.iter.traits.iterator.Iterator I A)
    (fn : core.ops.function.Fn T (U64 × A) (Option U64)) (f : T) (leaves : U64)
    (Inv : Nat → I → U64 → Prop)
    (step : ∀ c s start, Inv c s start → ∃ o s', it.next s = ok (o, s') ∧ (o = none → start = leaves) ∧
      ∀ a, o = some a → ∃ c' next, c = c' + 1 ∧ fn.call f (start, a) = ok (some next) ∧ Inv c' s' next)
    (c : Nat) : ∀ (s : I) (start : U64) (room : Usize), c ≤ room.val → Inv c s start →
      merkle.formal.environment.model.family.tiles_loop it fn s f leaves start room = ok true := by
  induction c with
  | zero =>
    intro s start room _ hs
    obtain ⟨o, s', e, h0, h1⟩ := step 0 s start hs
    unfold merkle.formal.environment.model.family.tiles_loop
    cases o with
    | none => simp [e, h0 rfl]
    | some a => obtain ⟨c', _, hc, _⟩ := h1 a rfl; omega
  | succ c ih =>
    intro s start room hr hs
    obtain ⟨o, s', e, h0, h1⟩ := step (c + 1) s start hs
    unfold merkle.formal.environment.model.family.tiles_loop
    cases o with
    | none => simp [e, h0 rfl]
    | some a =>
      obtain ⟨c', next, hc, hf, hi⟩ := h1 a rfl
      obtain rfl : c = c' := by omega
      have hr0 : ¬ room = 0#usize := by scalar_tac
      obtain ⟨r, er, hrv⟩ := sub room 1#usize (by scalar_tac)
      simp [e, hr0, er, hf]
      exact ih s' next r (by simp at hrv; omega) hi

/-- `nth` keeps an invariant that every step of the iterator keeps, and returns an item that some step
yields. -/
theorem nth_spec {I A : Type} (it : core.iter.traits.iterator.Iterator I A) (Inv : I → Prop)
    (Q : A → Prop) (step : ∀ s, Inv s → ∃ o s', it.next s = ok (o, s') ∧ Inv s' ∧ ∀ a, o = some a → Q a)
    (k : Nat) : ∀ (s : I) (index : Usize), index.val = k → Inv s →
      ∃ o, merkle.formal.environment.model.family.nth it s index = ok o ∧ ∀ a, o = some a → Q a := by
  induction k with
  | zero =>
    intro s index hi hs
    obtain ⟨o, s', e, _, q⟩ := step s hs
    refine ⟨o, ?_, q⟩
    unfold merkle.formal.environment.model.family.nth merkle.formal.environment.model.family.nth_loop
    have : ¬ index > 0#usize := by scalar_tac
    simp [this, e]
  | succ k ih =>
    intro s index hi hs
    obtain ⟨o, s', e, hs', q⟩ := step s hs
    have hpos : index > 0#usize := by scalar_tac
    cases o with
    | none =>
      refine ⟨none, ?_, by simp⟩
      unfold merkle.formal.environment.model.family.nth merkle.formal.environment.model.family.nth_loop
      simp [hpos, e]
    | some a =>
      obtain ⟨i', e', hi'⟩ := sub index 1#usize (by scalar_tac)
      obtain ⟨o, eo, qo⟩ := ih s' i' (by simp at hi'; omega) hs'
      refine ⟨o, ?_, qo⟩
      unfold merkle.formal.environment.model.family.nth merkle.formal.environment.model.family.nth_loop
      simp [hpos, e, e']
      exact eo

end families
