import Mathlib

/-! # The sizes of the MMR and the MMB

The arithmetic on natural numbers behind `Mmr.lean` and `Mmb.lean`: how many nodes a structure of
`n` leaves has. Checked; nothing here is trusted. -/

namespace families

/-! ## The MMR: `2 * n` nodes less the set bits of `n` -/

/-- The set bits of `n` below bit 64, as `u64::count_ones` counts them. -/
def ones (n : Nat) : Nat := (List.range 64).countP (fun i => n.testBit i)

theorem countP_range_succ_bit (f g : Nat → Bool) (h k : Nat) (hg : g h = false)
    (hf : ∀ i, f i = (g i || decide (i = h))) :
    (List.range k).countP f = (List.range k).countP g + if h < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.countP_append, ih, List.countP_singleton]
    rcases Nat.lt_trichotomy h k with hk | hk | hk
    · have : (f k) = g k := by rw [hf]; simp; omega
      simp [this, hk, Nat.lt_succ_of_lt hk]; omega
    · subst hk; simp [hf, hg]
    · have : (f k) = g k := by rw [hf]; simp; omega
      simp [this, Nat.not_lt.mpr hk.le, show ¬ h < k + 1 by omega]

/-- Setting a bit above every other one adds one. -/
theorem ones_add_pow {h m : Nat} (hh : h < 64) (hm : m < 2 ^ h) : ones (2 ^ h + m) = ones m + 1 := by
  have := countP_range_succ_bit (fun i => (2 ^ h + m).testBit i) (fun i => m.testBit i) h 64
    (Nat.testBit_lt_two_pow hm) (fun i => by
      rcases Nat.lt_trichotomy i h with hi | hi | hi
      · rw [Nat.testBit_two_pow_add_gt hi]; simp; omega
      · subst hi; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; simp
      · have h1 : m < 2 ^ i := hm.trans (Nat.pow_lt_pow_right (by norm_num) hi)
        have h2 : 2 ^ h + m < 2 ^ i := by
          have : 2 ^ (h + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
          have : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
          omega
        rw [Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h1]; simp; omega)
  simpa [ones, hh] using this

theorem ones_zero : ones 0 = 0 := by simp [ones]

theorem ones_le {n : Nat} (hn : n < 2 ^ 64) : ones n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [ones_zero]
    · have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
      have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      have h3 : n.log2 < 64 := (Nat.log2_lt (by omega)).mpr hn
      have h4 : 2 ^ (n.log2 + 1) = 2 * 2 ^ n.log2 := by ring
      have h5 : 0 < 2 ^ n.log2 := by positivity
      have := ones_add_pow (h := n.log2) (m := n - 2 ^ n.log2) h3 (by omega)
      rw [show 2 ^ n.log2 + (n - 2 ^ n.log2) = n by omega] at this
      have := ih (n - 2 ^ n.log2) (by omega) (by omega)
      omega

/-- The number of nodes of an MMR of `n` leaves. -/
def mmr (n : Nat) : Nat := 2 * n - ones n

/-- The first peak of `2 ^ h` leaves is a perfect tree. -/
theorem mmr_add_pow {h m : Nat} (hh : h < 63) (hm : m < 2 ^ h) :
    mmr (2 ^ h + m) = 2 ^ (h + 1) - 1 + mmr m := by
  have h1 := ones_add_pow (h := h) (m := m) (by omega) hm
  have h2 : 2 ^ h < 2 ^ 63 := Nat.pow_lt_pow_right (by norm_num) hh
  have h3 := ones_le (n := m) (by omega)
  have h4 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h5 : 0 < 2 ^ h := by positivity
  unfold mmr; omega

theorem le_mmr {n : Nat} (hn : n < 2 ^ 64) : n ≤ mmr n := by
  have := ones_le hn; unfold mmr; omega

theorem mmr_le (n : Nat) : mmr n ≤ 2 * n := by unfold mmr; omega

/-! ## The MMB: `2 * n` nodes less the logarithm of `n + 1` -/

/-- The number of nodes of an MMB of `n` leaves, and the position of its next leaf. -/
def mmb (n : Nat) : Nat := 2 * n - (n + 1).log2

theorem log2_le_self (n : Nat) : (n + 1).log2 ≤ n := by
  have := Nat.log2_self_le (n := n + 1) (by omega)
  have : (n + 1).log2 < 2 ^ (n + 1).log2 := Nat.lt_two_pow_self
  omega

theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans h)

theorem log2_succ_le (n : Nat) : (n + 1).log2 ≤ n.log2 + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; decide
  · have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (n.log2 + 2) = 2 * 2 ^ (n.log2 + 1) := by ring
    have := (Nat.log2_lt (n := n + 1) (k := n.log2 + 2) (by omega)).mpr (by omega)
    omega

theorem mmb_lt_succ (n : Nat) : mmb n < mmb (n + 1) := by
  have h1 := log2_succ_le (n + 1)
  have h2 := log2_le_self n
  have h3 := log2_le_self (n + 1)
  unfold mmb; omega

theorem mmb_strictMono : StrictMono mmb := strictMono_nat_of_lt_succ mmb_lt_succ

theorem le_mmb (n : Nat) : n ≤ mmb n := by have := log2_le_self n; unfold mmb; omega

/-- A number that ends the leaves of a node's birth: `2 ^ h` times `k` plus `3 * 2 ^ (h - 1)`. -/
def Birth (h n : Nat) : Prop := 1 ≤ h ∧ ∃ k, n + 2 = 2 ^ h * k + 3 * 2 ^ (h - 1)

/-- After the leaf at which a node is born, the next leaf skips that node. -/
theorem mmb_succ_of_birth {h n : Nat} (b : Birth h n) : mmb (n + 1) = mmb n + 2 := by
  obtain ⟨hh, k, hk⟩ := b
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have hk' : n + 2 = 2 ^ g * (2 * k + 3) := by
    rw [hk]; simp only [Nat.add_sub_cancel]; ring
  have hlog : (n + 2).log2 = (n + 1).log2 := by
    have h1 : (n + 2).log2 ≤ (n + 1).log2 + 1 := log2_succ_le (n + 1)
    have h2 := log2_mono (show n + 1 ≤ n + 2 by omega)
    by_contra hne
    have h3 : (n + 2).log2 = (n + 1).log2 + 1 := by omega
    have h4 : n + 1 < 2 ^ ((n + 1).log2 + 1) := Nat.lt_log2_self
    have h5 : 2 ^ ((n + 1).log2 + 1) ≤ n + 2 := by
      rw [← h3]; exact Nat.log2_self_le (by omega)
    have h6 : 2 ^ g * (2 * k + 3) = 2 ^ ((n + 1).log2 + 1) := by omega
    have h7 : (2 * k + 3) ∣ 2 ^ ((n + 1).log2 + 1) := ⟨2 ^ g, by rw [← h6]; ring⟩
    have h8 : Nat.Coprime (2 * k + 3) (2 ^ ((n + 1).log2 + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
    have := Nat.Coprime.eq_one_of_dvd h8 h7
    omega
  have := log2_le_self n
  unfold mmb
  rw [show n + 1 + 1 = n + 2 by ring, hlog]; omega

/-- The two children of a node are born earlier, a half and a quarter of its delay. -/
theorem birth_children {h n : Nat} (b : Birth h n) (hh : 2 ≤ h) :
    3 * 2 ^ (h - 2) ≤ n ∧ Birth (h - 1) (n - 3 * 2 ^ (h - 2)) ∧ Birth (h - 1) (n - 2 ^ (h - 2)) := by
  obtain ⟨_, k, hk⟩ := b
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show g + 2 - 1 = g + 1 by omega] at *
  have h0 : 0 < 2 ^ g := by positivity
  have e1 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have e2 : 2 ^ (g + 2) * k = 2 ^ (g + 1) * (2 * k) := by ring
  have e3 : 2 ^ (g + 1) * (2 * k + 1) = 2 ^ (g + 1) * (2 * k) + 2 ^ (g + 1) := by ring
  refine ⟨by omega, ⟨by omega, 2 * k, ?_⟩, ⟨by omega, 2 * k + 1, ?_⟩⟩ <;>
    simp only [show g + 1 - 1 = g by omega] <;> omega

end families
