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

/-- The numbers of bits below `l` add up if no bit is in both. -/
theorem countP_add (f g e : Nat → Bool) (l : List Nat)
    (h : ∀ i, (if f i then 1 else 0) = (if g i then 1 else 0) + (if e i then 1 else 0)) :
    l.countP f = l.countP g + l.countP e := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.countP_cons, ih]; have := h a; omega

/-- The bits of a multiple of `2 ^ h` and those below bit `h` add up. -/
theorem ones_split (h k m : Nat) (hm : m < 2 ^ h) : ones (2 ^ h * k + m) = ones (2 ^ h * k) + ones m := by
  refine countP_add _ _ _ _ (fun i => ?_)
  have h1 := Nat.testBit_two_pow_mul_add k hm i
  have h2 := Nat.testBit_two_pow_mul_add k (show 0 < 2 ^ h by positivity) i
  simp only [Nat.add_zero, Nat.zero_testBit] at h2
  rw [h1, h2]
  by_cases hi : i < h
  · simp [hi]
  · have : m.testBit i = false := Nat.testBit_lt_two_pow
      (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

theorem ones_pred_pow (h : Nat) (hh : h ≤ 64) : ones (2 ^ h - 1) = h := by
  induction h with
  | zero => simp [ones_zero]
  | succ h ih =>
    have h0 : 0 < 2 ^ h := by positivity
    have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    rw [show 2 ^ (h + 1) - 1 = 2 ^ h + (2 ^ h - 1) by omega, ones_add_pow (by omega) (by omega),
      ih (by omega)]

/-- An aligned block adds one bit if the next larger block is aligned too. -/
theorem ones_add_block {h s : Nat} (hh : h < 64) (hs : 2 ^ (h + 1) ∣ s) : ones (s + 2 ^ h) = ones s + 1 := by
  obtain ⟨k, rfl⟩ := hs
  rw [ones_split (h + 1) k (2 ^ h) (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  have := ones_add_pow (h := h) (m := 0) hh (by positivity)
  simp only [Nat.add_zero, ones_zero] at this
  omega

theorem ones_add_block_le (d : Nat) : ∀ h s : Nat, h + d = 64 → 2 ^ h ∣ s → ones (s + 2 ^ h) ≤ ones s + 1 := by
  induction d with
  | zero =>
    intro h s hd hs
    obtain rfl : h = 64 := by omega
    obtain ⟨k, rfl⟩ := hs
    have : ∀ k, ones (2 ^ 64 * k) = 0 := by
      intro k
      unfold ones
      rw [List.countP_eq_zero]
      intro i hi
      have hi := List.mem_range.mp hi
      have := Nat.testBit_two_pow_mul_add k (show 0 < 2 ^ 64 by positivity) i
      simp only [Nat.add_zero, hi, ite_true, Nat.zero_testBit] at this
      rw [this]; simp
    rw [show 2 ^ 64 * k + 2 ^ 64 = 2 ^ 64 * (k + 1) by ring, this, this]; omega
  | succ d ih =>
    intro h s hd hs
    by_cases h1 : 2 ^ (h + 1) ∣ s
    · rw [ones_add_block (by omega) h1]
    · obtain ⟨k, rfl⟩ := hs
      have e : 2 ^ (h + 1) = 2 ^ h * 2 := by ring
      obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
      · exact absurd ⟨j, by rw [e]; ring⟩ h1
      · have a1 := ones_add_block (h := h) (s := 2 ^ (h + 1) * j) (by omega) ⟨j, rfl⟩
        have a2 := ih (h + 1) (2 ^ (h + 1) * j) (by omega) ⟨j, rfl⟩
        rw [show 2 ^ h * (2 * j + 1) = 2 ^ (h + 1) * j + 2 ^ h by rw [e]; ring,
          show 2 ^ (h + 1) * j + 2 ^ h + 2 ^ h = 2 ^ (h + 1) * j + 2 ^ (h + 1) by rw [e]; ring]
        omega

/-- The position of the MMR's node with `2 ^ h` leaves from `s`. -/
def mmrNode (s h : Nat) : Nat := 2 * s + 2 ^ (h + 1) - 2 - ones s

theorem ones_le_any (n : Nat) : ones n ≤ n := by
  rcases Nat.lt_or_ge n (2 ^ 64) with h | h
  · exact ones_le h
  · have : ones n ≤ 64 := by unfold ones; exact List.countP_le_length.trans (by simp)
    omega

/-- The node follows its last leaf by its height. -/
theorem mmrNode_eq {s h : Nat} (hh : h ≤ 62) (hs : 2 ^ h ∣ s) : mmr (s + (2 ^ h - 1)) + h = mmrNode s h := by
  have h0 : 0 < 2 ^ h := by positivity
  have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h2 := ones_pred_pow h (by omega)
  have h3 := ones_le_any s
  have h4 := ones_le_any (2 ^ h - 1)
  obtain ⟨k, rfl⟩ := hs
  have := ones_split h k (2 ^ h - 1) (by omega)
  unfold mmr mmrNode; omega

theorem mmr_lt_succ (n : Nat) : mmr n < mmr (n + 1) := by
  have := ones_add_block_le 64 0 n (by omega) (by simp)
  have := ones_le_any n
  simp only [pow_zero] at *
  unfold mmr; omega

theorem mmr_strictMono : StrictMono mmr := strictMono_nat_of_lt_succ mmr_lt_succ

/-- A node comes before the leaf after its last one. -/
theorem mmrNode_lt {s h : Nat} (hh : h ≤ 62) (hs : 2 ^ h ∣ s) : mmrNode s h < mmr (s + 2 ^ h) := by
  have := ones_add_block_le (64 - h) h s (by omega) hs
  have := ones_le_any s
  have h0 : 0 < 2 ^ h := by positivity
  have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  unfold mmr mmrNode; omega

theorem mmrNode_inj {s h t g : Nat} (hh : h ≤ 62) (hg : g ≤ 62) (hs : 2 ^ h ∣ s) (ht : 2 ^ g ∣ t)
    (e : mmrNode s h = mmrNode t g) : s = t ∧ h = g := by
  have a1 := mmrNode_lt hh hs
  have a2 := mmrNode_lt hg ht
  have b1 := mmrNode_eq hh hs
  have b2 := mmrNode_eq hg ht
  have h0 : 0 < 2 ^ h := by positivity
  have g0 : 0 < 2 ^ g := by positivity
  have last : s + 2 ^ h = t + 2 ^ g := by
    rcases Nat.lt_trichotomy (s + 2 ^ h) (t + 2 ^ g) with c | c | c
    · have := mmr_strictMono.monotone (show s + 2 ^ h ≤ t + (2 ^ g - 1) by omega); omega
    · exact c
    · have := mmr_strictMono.monotone (show t + 2 ^ g ≤ s + (2 ^ h - 1) by omega); omega
  have hgh : h = g := by
    rw [show s + (2 ^ h - 1) = t + (2 ^ g - 1) by omega] at b1; omega
  subst hgh; exact ⟨by omega, rfl⟩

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

/-- The leaf at which the node with `2 ^ h` leaves from `s` is born. -/
def birthOf (s h : Nat) : Nat := s + 3 * 2 ^ (h - 1) - 2

theorem birth_birthOf {s h : Nat} (hh : 1 ≤ h) (hs : 2 ^ h ∣ s) : Birth h (birthOf s h) := by
  obtain ⟨k, rfl⟩ := hs
  have : 0 < 2 ^ (h - 1) := by positivity
  exact ⟨hh, k, by unfold birthOf; omega⟩

/-- The position of the MMB's node with `2 ^ h` leaves from `s`. -/
def mmbNode (s h : Nat) : Nat := if h = 0 then mmb s else mmb (birthOf s h) + 1

/-- One leaf is the birth of at most one node. -/
theorem birth_height {h g n : Nat} (a : Birth h n) (b : Birth g n) : h = g := by
  obtain ⟨a1, k, hk⟩ := a
  obtain ⟨b1, j, hj⟩ := b
  obtain ⟨h, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk hj
  have key : ∀ p q c d : Nat, p < q → 2 ^ (p + 1) * c + 3 * 2 ^ p ≠ 2 ^ (q + 1) * d + 3 * 2 ^ q := by
    intro p q c d hpq e
    obtain ⟨r, rfl⟩ : ∃ r, q = p + 1 + r := ⟨q - p - 1, by omega⟩
    have h0 : 0 < 2 ^ p := by positivity
    have e1 : 2 ^ (p + 1) * c + 3 * 2 ^ p = 2 ^ p * (2 * c + 3) := by ring
    have e2 : 2 ^ (p + 1 + r + 1) * d + 3 * 2 ^ (p + 1 + r) = 2 ^ p * (2 * (2 ^ r * (2 * d + 3))) := by ring
    rw [e1, e2] at e
    have := Nat.eq_of_mul_eq_mul_left h0 e
    omega
  rcases Nat.lt_trichotomy h g with c | c | c
  · exact absurd (hk.symm.trans hj) (key _ _ _ _ c)
  · omega
  · exact absurd (hj.symm.trans hk) (key _ _ _ _ c)

theorem mmbNode_inj {s h t g : Nat} (hs : 2 ^ h ∣ s) (ht : 2 ^ g ∣ t)
    (e : mmbNode s h = mmbNode t g) : s = t ∧ h = g := by
  have leaf : ∀ {n m h : Nat}, Birth h m → mmb n ≠ mmb m + 1 := by
    intro n m h b e
    have := mmb_succ_of_birth b
    rcases Nat.lt_or_ge m n with c | c
    · have := mmb_strictMono.monotone (show m + 1 ≤ n from c); omega
    · have := mmb_strictMono.monotone c; omega
  unfold mmbNode at e
  by_cases h0 : h = 0 <;> by_cases g0 : g = 0
  · simp only [h0, g0, ite_true] at e ⊢
    exact ⟨mmb_strictMono.injective e, trivial⟩
  · simp only [h0, g0, ite_true, ite_false] at e
    exact absurd e (leaf (birth_birthOf (by omega) ht))
  · simp only [h0, g0, ite_true, ite_false] at e
    exact absurd e.symm (leaf (birth_birthOf (by omega) hs))
  · simp only [h0, g0, ite_false] at e
    have e := mmb_strictMono.injective (show mmb (birthOf s h) = mmb (birthOf t g) by omega)
    have b1 := birth_birthOf (by omega) hs
    have b2 := birth_birthOf (by omega) ht
    rw [e] at b1
    obtain rfl := birth_height b1 b2
    have : 0 < 2 ^ (h - 1) := by positivity
    unfold birthOf at e
    exact ⟨by omega, rfl⟩

end families
