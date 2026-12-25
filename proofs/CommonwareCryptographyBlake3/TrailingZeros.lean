import Aeneas

/-! # Trailing zeros

The model of `trailing_zeros` of the library as a recursion on the number of bits, which returns on
every input. Checked; nothing here is trusted. -/

open Aeneas Aeneas.Std Result

/-- The position of the lowest set bit of a number of w bits, or w if it is zero. -/
def Nat.trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 0 then Nat.trailingZeros w (x / 2) + 1 else 0

namespace TrailingZeros

theorem find (w x : Nat) :
    ((List.range w).find? (fun i => x.testBit i)).getD w = Nat.trailingZeros w x := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    rw [List.range_succ_eq_map, List.find?_cons, Nat.trailingZeros]
    by_cases h : x % 2 = 0
    · rw [show x.testBit 0 = false by simp [Nat.testBit_zero, h], ite_eq_left h, ← ih (x / 2),
        List.find?_map]
      have e : ((fun i => x.testBit i) ∘ Nat.succ) = fun i => (x / 2).testBit i := by
        funext i; simp [Nat.testBit_succ]
      rw [e]
      cases (List.range w).find? (fun i => (x / 2).testBit i) <;> simp
    · rw [show x.testBit 0 = true by simp [Nat.testBit_zero]; omega, ite_eq_right h]; simp

theorem le (w x : Nat) : Nat.trailingZeros w x ≤ w := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    unfold Nat.trailingZeros
    split
    · have := ih (x / 2); omega
    · omega

/-- What `trailing_zeros` of a `usize` returns. -/
def usize (x : Usize) : U32 := ⟨BitVec.ofNat _ (Nat.trailingZeros UScalarTy.Usize.numBits x.val)⟩

/-- What `trailing_zeros` of a `u64` returns. -/
def u64 (x : U64) : U32 := ⟨BitVec.ofNat _ (Nat.trailingZeros 64 x.val)⟩

theorem mk (n : Nat) (h : n ≤ 64) : UScalar.tryMk .U32 n = ok (⟨BitVec.ofNat _ n⟩ : U32) := by
  have hv : (⟨BitVec.ofNat _ n⟩ : U32).val = n := by
    show (BitVec.ofNat _ n).toNat = n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  obtain ⟨v, e, hv'⟩ : ∃ v : U32, UScalar.tryMk .U32 n = ok v ∧ v.val = n := by
    have hs := UScalar.tryMk_eq .U32 n
    cases e : UScalar.tryMk .U32 n with
    | ret v => rw [e] at hs; exact ⟨v, rfl, hs.1⟩
    | _ => rw [e] at hs; simp [UScalar.inBounds, UScalarTy.numBits] at hs; try omega
  rw [e]; congr 1; exact UScalar.eq_of_val_eq (hv'.trans hv.symm)

theorem usize_eq (x : Usize) : core.num.Usize.trailing_zeros x = ok (usize x) := by
  have h : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega
  have h1 := le UScalarTy.Usize.numBits x.val
  unfold core.num.Usize.trailing_zeros usize
  simp only [find]
  exact mk _ (by omega)

theorem u64_eq (x : U64) : core.num.U64.trailing_zeros x = ok (u64 x) := by
  have h1 := le 64 x.val
  unfold core.num.U64.trailing_zeros u64
  rw [find]
  exact mk _ h1

theorem val (n : Nat) (h : n ≤ 64) : (⟨BitVec.ofNat _ n⟩ : U32).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem u64_val (x : U64) : (u64 x).val = Nat.trailingZeros 64 x.val := val _ (le 64 x.val)

theorem usize_val (x : Usize) :
    (usize x).val = Nat.trailingZeros System.Platform.numBits x.val := by
  have h1 := le UScalarTy.Usize.numBits x.val
  have h : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega
  have h2 : UScalarTy.Usize.numBits = System.Platform.numBits := by simp only [UScalarTy.numBits]
  rw [← h2]
  exact val _ (by omega)

end TrailingZeros
