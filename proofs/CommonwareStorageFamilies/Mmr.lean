import CommonwareStorageFamilies.Ops

/-! # The MMR meets the assumptions about a family

Proves the claims of `storage/src/merkle/mmr/formal/claims.rs`. `children` stays above zero on the
root of a perfect tree (`mmr_children`). `PeakIterator` walks the peaks of a size: at each step the
trees it has passed, `base` nodes, and the `m` leaves it has left make up the size (`Walk`), so it
stops above zero and never meets a second tree of the same height. Checked; nothing here is
trusted. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result
open commonware_storage

namespace families
namespace Mmr

local notation "next" => merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next
local notation "next_loop" => merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
local notation "splits" => merkle.mmr.formal.claims.terms.splits
local notation "l2p" => merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.location_to_position
local notation "peaks" => merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.peaks
local notation "children" => merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.children

/-- The position `v`. -/
abbrev at_ (v : U64) : merkle.position.Position merkle.mmr.Family := (v, ())

theorem splits_eq (p : U64) (h : U32) :
    splits (at_ p) h = ok (decide (h.val ≠ 0 ∧ h.val < 63 ∧ 2 ^ (h.val + 1) - 2 ≤ p.val)) := by
  unfold merkle.mmr.formal.claims.terms.splits
  by_cases h0 : h = 0#u32
  · subst h0; simp
  · have h0' := ne_zero32 h0
    by_cases h1 : h.val < 63
    · have hp : 2 ^ (h.val + 1) < 2 ^ 64 := pow_lt (by omega)
      have he := pow_succ2 h.val
      have h2 := pow_pos2 h.val
      obtain ⟨v, ev, hv⟩ := shl 2#u64 h (by omega) (by simp; omega)
      obtain ⟨w, ew, hw⟩ := sub v 2#u64 (by rw [hv]; simp)
      have h1' : h < 63#u32 := by scalar_tac
      simp [h0, h1', ev, ew, h0', h1]
      simp at hv hw
      constructor <;> intro hx <;> scalar_tac
    · have h1' : ¬ h < 63#u32 := by scalar_tac
      simp [h0, h1', h1]

/-- What `PeakIterator` keeps at `s`: it is done, or the `base` nodes it has passed and those of the
`m` leaves it has left, fewer than `2 ^ k`, make up the size, and it stands at the root of the tree of
`2 ^ (k - 1)` leaves after `base`. -/
def Walk (k : Nat) (s : merkle.mmr.iterator.PeakIterator) : Prop :=
  k = 0 ∧ s.two_h.val ≤ 1 ∨
  1 ≤ k ∧ k ≤ 63 ∧ s.two_h.val = 2 ^ k ∧ ∃ base m, m < 2 ^ k ∧ s.size.1.val = base + mmr m ∧
    0 < s.size.1.val ∧ s.size.1.val < 2 ^ 63 ∧ s.node_pos.1.val = base + 2 ^ k - 2

def Yields (a : merkle.position.Position merkle.mmr.Family × U32) : Prop :=
  a.2.val = 0 ∨ splits a.1 a.2 = ok true

theorem next_loop_spec (k : Nat) : ∀ s, Walk k s →
    ∃ o p q t, next_loop s = ok (o, p, q, t) ∧
      (∃ k', Walk k' { size := p, node_pos := q, two_h := t }) ∧ ∀ a, o = some a → Yields a := by
  induction k with
  | zero =>
    rintro ⟨⟨size, _⟩, ⟨pos, _⟩, two_h⟩ hs
    have ht : two_h.val ≤ 1 := by
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    refine ⟨none, (size, ()), (pos, ()), two_h, ?_, ⟨0, Or.inl ⟨rfl, ht⟩⟩, by simp⟩
    unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
    have : ¬ two_h > 1#u64 := by scalar_tac
    simp [this]
  | succ k ih =>
    rintro ⟨⟨size, _⟩, ⟨pos, _⟩, two_h⟩ hs
    rcases hs with ⟨h, _⟩ | ⟨_, hk, ht, base, m, hm, hsize, hpos0, hmax, hpos⟩
    · omega
    simp only at ht hsize hpos0 hmax hpos
    have e1 := pow_succ2 k
    have e2 := pow_pos2 k
    have e3 : 2 ^ (k + 1) ≤ 2 ^ 63 := pow_le hk
    have hgt : two_h > 1#u64 := by
      have : 1 < two_h.val := by omega
      scalar_tac
    have hm64 : m < 2 ^ 64 := by omega
    by_cases hlt : pos.val < size.val
    · -- The tree of 2 ^ k leaves is a peak.
      have hmk : 2 ^ k ≤ m := by
        by_contra hc
        have := mmr_le m
        omega
      have hsz := mmr_add_pow (h := k) (m := m - 2 ^ k) (by omega) (by omega)
      rw [show 2 ^ k + (m - 2 ^ k) = m by omega] at hsz
      have hrest := mmr_le (m - 2 ^ k)
      obtain ⟨i2, e_tz, h_tz⟩ := trailing_zeros_pow two_h (k + 1) (by omega) ht
      obtain ⟨i3, e_i3, h_i3⟩ := sub i2 1#u32 (by simp; omega)
      obtain ⟨rhs, e_rhs, h_rhs⟩ := sub two_h 1#u64 (by simp; omega)
      obtain ⟨i4, e_i4, h_i4⟩ := add pos rhs (by rw [max64]; simp at h_rhs; omega)
      simp at h_i3 h_rhs
      refine ⟨some ((pos, ()), i3), (size, ()), (i4, ()), two_h, ?_,
        ⟨k + 1, Or.inr ⟨by omega, hk, ht, base + (2 ^ (k + 1) - 1), m - 2 ^ k, by omega, ?_, hpos0,
          hmax, ?_⟩⟩, ?_⟩
      · unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
        have hge : size.val ≤ i4.val := by omega
        simp [hgt, lift, cmp_lt, hlt, e_tz, e_i3, e_rhs, e_i4, cmp_ge, hge, massert]
      · simp only; omega
      · simp only; omega
      · intro a ha
        obtain rfl := Option.some.inj ha
        by_cases h0 : i3.val = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          rw [splits_eq]
          have : i3.val + 1 = k + 1 := by omega
          simp only [ok.injEq, decide_eq_true_eq, this]
          exact ⟨h0, by omega, by omega⟩
    · -- Descend to the left child.
      have hmk : m < 2 ^ k := by
        by_contra hc
        have hsz := mmr_add_pow (h := k) (m := m - 2 ^ k) (by omega) (by omega)
        rw [show 2 ^ k + (m - 2 ^ k) = m by omega] at hsz
        omega
      have hbase : k = 0 → 1 ≤ base := by
        intro h; subst h
        have : m = 0 := by omega
        subst this
        simp [mmr] at hsize; omega
      obtain ⟨rhs, e_rhs, h_rhs⟩ := shr_one two_h
      have h_rhs' : rhs.val = 2 ^ k := by omega
      obtain ⟨i2, e_i2, h_i2⟩ := sub pos rhs (by
        rcases Nat.eq_zero_or_pos k with h | h
        · have := hbase h; subst h; simp at *; omega
        · omega)
      have hw : Walk k { size := (size, ()), node_pos := (i2, ()), two_h := rhs } := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; exact Or.inl ⟨rfl, by simp only; omega⟩
        · refine Or.inr ⟨h, by omega, h_rhs', base, m, hmk, hsize, hpos0, hmax, ?_⟩
          simp only; omega
      obtain ⟨o, p, q, t, e, hw', hy⟩ := ih _ hw
      refine ⟨o, p, q, t, ?_, hw', hy⟩
      unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
      simp [hgt, lift, cmp_lt, hlt, e_rhs, e_i2]
      exact e

theorem next_spec (s) (hs : ∃ k, Walk k s) :
    ∃ o s', next s = ok (o, s') ∧ (∃ k, Walk k s') ∧ ∀ a, o = some a → Yields a := by
  obtain ⟨k, hs⟩ := hs
  obtain ⟨o, p, q, t, e, hw, hy⟩ := next_loop_spec k s hs
  refine ⟨o, _, ?_, hw, hy⟩
  unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next
  simp [e]

theorem l2p_eq (n : U64) (hn : n.val ≤ 2 ^ 62) :
    ∃ p : U64, l2p (n, ()) = ok (at_ p) ∧ p.val = mmr n.val := by
  have ho := ones_le (n := n.val) (by omega)
  obtain ⟨c, ec, hc⟩ := count_ones n
  have hm := core.num.checked_mul_UScalar_bv_spec n 2#u64
  have hmul : ∃ d : U64, U64.checked_mul n 2#u64 = some d ∧ d.val = 2 * n.val := by
    unfold U64.checked_mul
    split at hm
    · rename_i z hz; exact ⟨z, hz, by have := hm.2.1; simp at this; omega⟩
    · exfalso; have : n.val * 2 ≤ U64.max := by scalar_tac
      simp at hm; omega
  obtain ⟨d, ed, hd⟩ := hmul
  obtain ⟨p, ep, hp⟩ := sub d (UScalar.cast .U64 c) (by simp; omega)
  refine ⟨p, ?_, by simp at hp; unfold mmr; omega⟩
  unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.location_to_position
  simp [lift, ed, core.option.Option.expect, Result.ofOption, ec, ep]

theorem peaks_spec (p : U64) (n : Nat) (hn : n ≤ 2 ^ 62) (hp : p.val = mmr n) :
    ∃ s, peaks (at_ p) = ok s ∧ ∃ k, Walk k s := by
  unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.peaks
    merkle.mmr.iterator.PeakIterator.new
  by_cases h0 : p = 0#u64
  · subst h0
    refine ⟨{ size := (0#u64, ()), node_pos := (0#u64, ()), two_h := 0#u64 }, ?_,
      0, Or.inl ⟨rfl, by simp⟩⟩
    simp [merkle.mmr.iterator.PeakIterator.Insts.CoreDefaultDefault.default]
    rfl
  have hp0 : 0 < p.val := by
    rcases Nat.eq_zero_or_pos p.val with h | h
    · exact absurd (by scalar_tac) h0
    · exact h
  have hle := le_mmr (n := n) (by omega)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [mmr] at hp; omega
    · exact h
  have hlt : p.val < 2 ^ 63 := by
    have h1 : 0 < ones n := by
      have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
      have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      have h3 : n.log2 < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
      have := ones_add_pow (h := n.log2) (m := n - 2 ^ n.log2) h3 (by rw [pow_succ2] at h2; omega)
      rw [show 2 ^ n.log2 + (n - 2 ^ n.log2) = n by omega] at this
      omega
    have := ones_le (n := n) (by omega)
    unfold mmr at hp; omega
  -- 2 ^ L is the first power of two above the size.
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 p.val + 1 := ⟨_, rfl⟩
  have hL1 : 2 ^ (L - 1) ≤ p.val := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hL2 : p.val < 2 ^ L := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hL3 : L ≤ 63 := by
    by_contra hc
    have : 2 ^ 63 ≤ 2 ^ (L - 1) := pow_le (by omega)
    omega
  have hlz : (core.num.U64.leading_zeros p).val = 64 - L := by
    have hbv : p.bv ≠ 0 := by
      intro h; have : p.val = 0 := by simp [← UScalar.bv_toNat, h]
      omega
    have : BitVec.leadingZeros p.bv = 64 - L := by
      unfold BitVec.leadingZeros
      rw [if_neg hbv, hL]; simp; omega
    change (BitVec.ofNat 32 (BitVec.leadingZeros p.bv)).toNat = _
    rw [this]; simp; omega
  obtain ⟨start, es, hs⟩ := shr core.num.U64.MAX (core.num.U64.leading_zeros p) (by omega)
  have hstart : start.val = 2 ^ L - 1 := by
    rw [hs, hlz]
    have hM : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
    have h64 : 2 ^ L * 2 ^ (64 - L) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    have hpos := pow_pos2 (64 - L)
    have hposL := pow_pos2 L
    rw [hM]
    apply Nat.div_eq_of_lt_le
    · have : (2 ^ L - 1) * 2 ^ (64 - L) = 2 ^ L * 2 ^ (64 - L) - 2 ^ (64 - L) := by
        rw [Nat.sub_mul, one_mul]
      omega
    · rw [show 2 ^ L - 1 + 1 = 2 ^ L by omega]; omega
  have hnL : n < 2 ^ L := by omega
  have hLp : 2 ^ L ≤ 2 ^ 63 := pow_le hL3
  have hL4 : 2 ≤ 2 ^ L := by
    have := pow_le (k := 1) (n := L) (by omega); simpa using this
  have hne : ¬ start = core.num.U64.MAX := by
    intro h; rw [h] at hstart; simp [core.num.U64.MAX, U64.rMax] at hstart; omega
  obtain ⟨i2, e2, h2⟩ := trailing_ones_pow start L (by omega) hstart
  obtain ⟨two_h, et, ht⟩ := shl 1#u64 i2 (by omega) (by rw [h2]; simp; omega)
  obtain ⟨pos, epos, hpos⟩ := sub start 1#u64 (by show 1 ≤ start.val; omega)
  simp at hpos
  refine ⟨{ size := (p, ()), node_pos := (pos, ()), two_h }, ?_, L,
    Or.inr ⟨by omega, hL3, by simp [ht, h2], 0, n, hnL, ?_, hp0, hlt, ?_⟩⟩
  rotate_left
  · simp only; omega
  · simp only [Nat.zero_add]; rw [hpos, hstart]; omega
  simp [h0, lift, es, hne, e2, et, epos]

end Mmr

theorem mmr_peaks_split (input) : merkle.mmr.formal.claims.peaks_split input = ok true := by
  obtain ⟨leaves, index⟩ := input
  unfold merkle.mmr.formal.claims.peaks_split
  have hM : merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.MAX_LEAVES
      = (4611686018427387904#u64, ()) := by
    unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.MAX_LEAVES
    rfl
  by_cases h : leaves > 4611686018427387904#u64
  · rw [hM]
    show (if leaves > 4611686018427387904#u64 then ok true else _) = ok true
    rw [if_pos h]
  · have hn : leaves.val ≤ 2 ^ 62 := by scalar_tac
    obtain ⟨p, ep, hp⟩ := Mmr.l2p_eq leaves hn
    obtain ⟨s, es, hs⟩ := Mmr.peaks_spec p leaves.val hn hp
    obtain ⟨o, eo, ho⟩ := nth_spec
      merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32
      (fun s => ∃ k, Mmr.Walk k s) Mmr.Yields Mmr.next_spec index.val s
      index rfl hs
    rw [hM]
    show (if leaves > 4611686018427387904#u64 then ok true else _) = ok true
    rw [if_neg h]
    cases o with
    | none => simp [ep, es, eo]
    | some a =>
      obtain ⟨q, height⟩ := a
      rcases ho _ rfl with hz | hz
      · have : height = 0#u32 := by simp only at hz; scalar_tac
        simp [ep, es, eo, this]
      · by_cases h0 : height = 0#u32
        · simp [ep, es, eo, h0]
        · simp [ep, es, eo, h0]; exact hz

theorem mmr_children_split (input) : merkle.mmr.formal.claims.children_split input = ok true := by
  obtain ⟨p, h⟩ := input
  unfold merkle.mmr.formal.claims.children_split
  by_cases h0 : h = 0#u32
  · simp [h0]
  have h0' := ne_zero32 h0
  simp only [h0, reduceIte, Mmr.splits_eq, bind_tc_ok]
  by_cases hs : h.val ≠ 0 ∧ h.val < 63 ∧ 2 ^ (h.val + 1) - 2 ≤ p.val
  · obtain ⟨_, h1, h2⟩ := hs
    have hp : 2 ^ h.val < 2 ^ 63 := pow_lt h1
    have he := pow_succ2 h.val
    have hpos := pow_pos2 h.val
    have hge : 2 ≤ 2 ^ h.val := by have := pow_le (k := 1) (n := h.val) (by omega); simpa using this
    obtain ⟨rhs, e1, hr⟩ := shl 1#u64 h (by omega) (by simp; omega)
    simp at hr
    obtain ⟨l, el, hl⟩ := sub p rhs (by omega)
    obtain ⟨r, er, hr'⟩ := sub p 1#u64 (by simp; omega)
    simp at hr'
    have hc : merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.children
        (p, ()) h = ok (Mmr.at_ l, Mmr.at_ r) := by
      unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.children
      simp [e1, el, er]
    simp only [show (h.val ≠ 0 ∧ h.val < 63 ∧ 2 ^ (h.val + 1) - 2 ≤ p.val) from ⟨h0', h1, h2⟩, hc,
      decide_true, reduceIte, bind_tc_ok]
    by_cases h3 : h = 1#u32
    · simp [h3]
    · have h3' : h.val ≠ 1 := by intro e; apply h3; scalar_tac
      obtain ⟨i, ei, hi⟩ := sub h 1#u32 (by simp; omega)
      simp at hi
      have hi1 : i.val + 1 = h.val := by omega
      have a1 : (i.val ≠ 0 ∧ i.val < 63 ∧ 2 ^ (i.val + 1) - 2 ≤ l.val) := ⟨by omega, by omega, by rw [hi1]; omega⟩
      have a2 : (i.val ≠ 0 ∧ i.val < 63 ∧ 2 ^ (i.val + 1) - 2 ≤ r.val) := ⟨by omega, by omega, by rw [hi1]; omega⟩
      have s1 := Mmr.splits_eq l i
      have s2 := Mmr.splits_eq r i
      rw [decide_eq_true a1] at s1
      rw [decide_eq_true a2] at s2
      simp [h3, ei, s1, s2]
  · simp only [hs, decide_false]; simp

end families
