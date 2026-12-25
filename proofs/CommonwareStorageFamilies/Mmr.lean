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

local notation "node" => merkle.mmr.formal.claims.terms.node

theorem max_leaves : merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.MAX_LEAVES
    = (4611686018427387904#u64, ()) := by
  unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.MAX_LEAVES
  rfl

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

/-- `terms::node` gives the positions `mmrNode` of the nodes whose leaves are aligned and allowed. -/
theorem node_some (s : U64) (h : U32) (hh : h.val ≤ 62) (ha : 2 ^ h.val ∣ s.val)
    (hb : s.val + 2 ^ h.val ≤ 2 ^ 62) :
    ∃ p, node (s, ()) h = ok (some (at_ p)) ∧ p.val = mmrNode s.val h.val := by
  have hp : 2 ^ h.val ≤ 2 ^ 62 := pow_le hh
  have h0 := pow_pos2 h.val
  have e0 : ¬ h > 62#u32 := by scalar_tac
  obtain ⟨w, ew, hw⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at hw
  obtain ⟨m, em, hm⟩ := ex_of_spec (UScalar.rem_spec s (y := w) (by omega))
  have hm0 : m = 0#u64 := by
    apply UScalar.eq_of_val_eq; rw [hm, hw]; simpa using Nat.mod_eq_zero_of_dvd ha
  obtain ⟨d, ed, hd⟩ := sub 4611686018427387904#u64 w (by simp; omega)
  simp at hd
  have e1 : ¬ s > d := by scalar_tac
  obtain ⟨x, ex, hx⟩ := sub w 1#u64 (by simp; omega)
  simp at hx
  obtain ⟨l, el, hl⟩ := add s x (by rw [max64]; omega)
  obtain ⟨q, eq, hq⟩ := l2p_eq l (by omega)
  have hv := mmrNode_eq hh ha
  rw [show s.val + (2 ^ h.val - 1) = l.val by omega] at hv
  have := mmr_le l.val
  obtain ⟨p, ep, hpv⟩ := add q (UScalar.cast .U64 h) (by rw [max64]; simp; omega)
  simp at hpv
  refine ⟨p, ?_, by omega⟩
  unfold merkle.mmr.formal.claims.terms.node
  rw [max_leaves]
  simp only [e0, ite_false, ew, em, hm0, bind_tc_ok]
  have e1' : ¬ d.val < s.val := by scalar_tac
  simp [em, hm0, ed, e1, e1', ex, el, eq, lift, ep]

theorem node_inv (s : U64) (h : U32) (p) (e : node (s, ()) h = ok (some p)) :
    h.val ≤ 62 ∧ 2 ^ h.val ∣ s.val ∧ s.val + 2 ^ h.val ≤ 2 ^ 62 := by
  unfold merkle.mmr.formal.claims.terms.node at e
  rw [max_leaves] at e
  by_cases e0 : h > 62#u32
  · simp [e0] at e
  have hh : h.val ≤ 62 := by scalar_tac
  have hp : 2 ^ h.val ≤ 2 ^ 62 := pow_le hh
  have h0 := pow_pos2 h.val
  obtain ⟨w, ew, hw⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at hw
  obtain ⟨m, em, hm⟩ := ex_of_spec (UScalar.rem_spec s (y := w) (by omega))
  obtain ⟨d, ed, hd⟩ := sub 4611686018427387904#u64 w (by simp; omega)
  simp at hd
  simp only [e0, ite_false, ew, em, ed, bind_tc_ok] at e
  by_cases hm0 : m = 0#u64
  · by_cases e1 : s > d
    · have e1' : d.val < s.val := by scalar_tac
      simp [em, ed, hm0, e1'] at e
    · refine ⟨hh, ?_, by scalar_tac⟩
      rw [hm0, hw] at hm
      exact Nat.dvd_of_mod_eq_zero (by simpa using hm.symm)
  · have : ¬ m.val = 0 := fun h => hm0 (UScalar.eq_of_val_eq (by simpa using h))
    simp [em, hm0, this] at e

theorem node_returns (s : U64) (h : U32) : ∃ o, node (s, ()) h = ok o := by
  by_cases hd : h.val ≤ 62 ∧ 2 ^ h.val ∣ s.val ∧ s.val + 2 ^ h.val ≤ 2 ^ 62
  · obtain ⟨p, ep, -⟩ := node_some s h hd.1 hd.2.1 hd.2.2; exact ⟨_, ep⟩
  unfold merkle.mmr.formal.claims.terms.node
  rw [max_leaves]
  by_cases e0 : h > 62#u32
  · exact ⟨none, by simp [e0]⟩
  have hh : h.val ≤ 62 := by scalar_tac
  have hp : 2 ^ h.val ≤ 2 ^ 62 := pow_le hh
  have h0 := pow_pos2 h.val
  obtain ⟨w, ew, hw⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at hw
  obtain ⟨m, em, hm⟩ := ex_of_spec (UScalar.rem_spec s (y := w) (by omega))
  obtain ⟨d, ed, hd'⟩ := sub 4611686018427387904#u64 w (by simp; omega)
  simp at hd'
  refine ⟨none, ?_⟩
  simp only [e0, ite_false, ew, em, ed, bind_tc_ok]
  by_cases hm0 : m = 0#u64
  · have e1 : s > d := by
      by_contra hc
      refine hd ⟨hh, ?_, by scalar_tac⟩
      rw [hm0, hw] at hm
      exact Nat.dvd_of_mod_eq_zero (by simpa using hm.symm)
    have e1' : d.val < s.val := by scalar_tac
    have e1'' : ¬ s.val ≤ d.val := by omega
    simp [em, ed, hm0, e1', e1'']
  · have : ¬ m.val = 0 := fun h => hm0 (UScalar.eq_of_val_eq (by simpa using h))
    simp [em, hm0, this]

theorem children_eq (p : U64) (h : U32) (hh : h.val ≤ 62) (hge : 2 ^ h.val ≤ p.val) :
    ∃ l r, children (at_ p) h = ok (at_ l, at_ r) ∧ l.val = p.val - 2 ^ h.val ∧ r.val = p.val - 1 := by
  have hp : 2 ^ h.val ≤ 2 ^ 62 := pow_le hh
  have hpos := pow_pos2 h.val
  obtain ⟨rhs, e1, hr⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at hr
  obtain ⟨l, el, hl⟩ := sub p rhs (by omega)
  obtain ⟨r, er, hr'⟩ := sub p 1#u64 (by simp; omega)
  simp at hr'
  refine ⟨l, r, ?_, by omega, hr'⟩
  unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.children
  simp [e1, el, er]

/-- What `PeakIterator` keeps at `s`: it is done, or the `base` nodes it has passed and those of the
`m` leaves it has left, fewer than `2 ^ k`, make up the size, and it stands at the root of the tree of
`2 ^ (k - 1)` leaves after `base`. -/
def Walk (k : Nat) (s : merkle.mmr.iterator.PeakIterator) : Prop :=
  k = 0 ∧ s.two_h.val ≤ 1 ∨
  1 ≤ k ∧ k ≤ 63 ∧ s.two_h.val = 2 ^ k ∧ ∃ base m, m < 2 ^ k ∧ s.size.1.val = base + mmr m ∧
    0 < s.size.1.val ∧ s.size.1.val < 2 ^ 63 ∧ s.node_pos.1.val = base + 2 ^ k - 2

def Yields (a : merkle.position.Position merkle.mmr.Family × U32) : Prop :=
  a.2.val = 0 ∨ splits a.1 a.2 = ok true

/-- What `PeakIterator` keeps at `s` when it has passed the first `start` of `leaves` leaves and yields
at most `c` more peaks: it is done, or fewer than `2 ^ k` leaves are left, and the next tree of
`2 ^ (k - 1)` leaves is aligned. -/
def Tile (leaves c : Nat) (s : merkle.mmr.iterator.PeakIterator) (start : Nat) : Prop :=
  (s.two_h.val ≤ 1 ∧ start = leaves) ∨
  ∃ k m, k ≤ 62 ∧ k ≤ c ∧ s.two_h.val = 2 ^ (k + 1) ∧ m < 2 ^ (k + 1) ∧ start + m = leaves ∧
    2 ^ k ∣ start ∧ (k = c → m < 2 ^ k) ∧ (m < 2 ^ k ∨ 2 ^ (k + 1) ∣ start) ∧
    s.size.1.val = mmr start + mmr m ∧ s.size.1.val < 2 ^ 63 ∧ 0 < s.size.1.val ∧
    s.node_pos.1.val = mmr start + 2 ^ (k + 1) - 2

/-- A step of the iterator yields the node of the leaves that follow those passed. -/
def Next (leaves c start : Nat) (o : Option (merkle.position.Position merkle.mmr.Family × U32))
    (s : merkle.mmr.iterator.PeakIterator) : Prop :=
  (o = none → start = leaves) ∧ ∀ a, o = some a → a.2.val ≤ 62 ∧ 2 ^ a.2.val ∣ start ∧
    start + 2 ^ a.2.val ≤ leaves ∧ a.1.1.val = mmrNode start a.2.val ∧
    ∃ c', c = c' + 1 ∧ Tile leaves c' s (start + 2 ^ a.2.val)

theorem mmr_add_block {s k : Nat} (hk : k ≤ 62) (hs : 2 ^ (k + 1) ∣ s) :
    mmr (s + 2 ^ k) = mmr s + 2 ^ (k + 1) - 1 := by
  have := ones_add_block (show k < 64 by omega) hs
  have := ones_le_any s
  have h0 := pow_pos2 k
  have h1 := pow_succ2 k
  unfold mmr; omega

theorem next_loop_tile (leaves : Nat) (n : Nat) : ∀ c s start, s.two_h.val < 2 ^ n → Tile leaves c s start →
    ∃ o p q t, next_loop s = ok (o, p, q, t) ∧
      Next leaves c start o { size := p, node_pos := q, two_h := t } := by
  induction n with
  | zero =>
    intro c s start hn hs
    rcases hs with ⟨h, hl⟩ | ⟨k, m, _, _, h, _⟩
    · refine ⟨none, s.size, s.node_pos, s.two_h, ?_, fun _ => hl, by simp⟩
      unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
      have : ¬ s.two_h > 1#u64 := by scalar_tac
      simp [this]
    · have := pow_pos2 (k + 1); simp at hn; omega
  | succ n ih =>
    rintro c ⟨⟨size, _⟩, ⟨pos, _⟩, two_h⟩ start hn hs
    rcases hs with ⟨h, hl⟩ | ⟨k, m, hk, hkc, ht, hm, hst, ha, hc, hA, hsize, hmax, hpos0, hpos⟩
    · refine ⟨none, (size, ()), (pos, ()), two_h, ?_, fun _ => hl, by simp⟩
      unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
      have : ¬ two_h > 1#u64 := by simp only at h; scalar_tac
      simp [this]
    simp only at ht hsize hpos0 hmax hpos
    have e1 := pow_succ2 k
    have e2 := pow_pos2 k
    have e3 : 2 ^ (k + 1) ≤ 2 ^ 63 := pow_le (by omega)
    have hgt : two_h > 1#u64 := by
      have : 1 < two_h.val := by omega
      scalar_tac
    by_cases hlt : pos.val < size.val
    · -- The tree of 2 ^ k leaves is a peak.
      have hmk : 2 ^ k ≤ m := by
        by_contra hc
        have := mmr_le m
        omega
      have ha' : 2 ^ (k + 1) ∣ start := by rcases hA with h | h; omega; exact h
      have hsz := mmr_add_pow (h := k) (m := m - 2 ^ k) (by omega) (by omega)
      rw [show 2 ^ k + (m - 2 ^ k) = m by omega] at hsz
      have hrest := mmr_le (m - 2 ^ k)
      have hblock := mmr_add_block hk ha'
      obtain ⟨i2, e_tz, h_tz⟩ := trailing_zeros_pow two_h (k + 1) (by omega) ht
      obtain ⟨i3, e_i3, h_i3⟩ := sub i2 1#u32 (by simp; omega)
      obtain ⟨rhs, e_rhs, h_rhs⟩ := sub two_h 1#u64 (by simp; omega)
      obtain ⟨i4, e_i4, h_i4⟩ := add pos rhs (by rw [max64]; simp at h_rhs; omega)
      simp at h_i3 h_rhs
      have hi3 : i3.val = k := by omega
      refine ⟨some ((pos, ()), i3), (size, ()), (i4, ()), two_h, ?_, by simp, ?_⟩
      · unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
        have hge : size.val ≤ i4.val := by omega
        simp [hgt, lift, cmp_lt, hlt, e_tz, e_i3, e_rhs, e_i4, cmp_ge, hge, massert]
      · intro a h
        obtain rfl := Option.some.inj h
        simp only [hi3]
        have hle := ones_le_any start
        refine ⟨hk, ha, by omega, by unfold mmr at hpos; unfold mmrNode; omega, c - 1, by omega,
          Or.inr ⟨k, m - 2 ^ k, hk, by omega, ht, by omega, by omega, Nat.dvd_add ha (dvd_refl _),
            fun _ => by omega, Or.inl (by omega), ?_, hmax, hpos0, ?_⟩⟩
        · simp only; omega
        · simp only; omega
    · -- Descend to the left child.
      have hmk : m < 2 ^ k := by
        by_contra hc
        have ha' : 2 ^ (k + 1) ∣ start := by rcases hA with h | h; omega; exact h
        have hsz := mmr_add_pow (h := k) (m := m - 2 ^ k) (by omega) (by omega)
        rw [show 2 ^ k + (m - 2 ^ k) = m by omega] at hsz
        omega
      obtain ⟨rhs, e_rhs, h_rhs⟩ := shr_one two_h
      have h_rhs' : rhs.val = 2 ^ k := by omega
      have hs0 : k = 0 → 1 ≤ mmr start := by
        intro h; subst h
        obtain rfl : m = 0 := by omega
        have : mmr 0 = 0 := rfl
        omega
      obtain ⟨i2, e_i2, h_i2⟩ := sub pos rhs (by
        rcases Nat.eq_zero_or_pos k with h | h
        · have := hs0 h; subst h; simp at *; omega
        · omega)
      have hw : Tile leaves c { size := (size, ()), node_pos := (i2, ()), two_h := rhs } start := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; exact Or.inl ⟨by simp only; omega, by omega⟩
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          refine Or.inr ⟨j, m, by omega, by omega, h_rhs', hmk, hst,
            (Nat.pow_dvd_pow 2 (by omega)).trans ha, fun h => by omega, Or.inr ha, hsize, hmax, hpos0, ?_⟩
          simp only; omega
      obtain ⟨o, p, q, t, e, hy⟩ := ih c _ start (by simp only; rw [pow_succ2] at hn; simp only at hn; omega) hw
      refine ⟨o, p, q, t, ?_, hy⟩
      unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next_loop
      simp [hgt, lift, cmp_lt, hlt, e_rhs, e_i2]
      exact e

theorem next_tile (leaves c : Nat) (s) (start : Nat) (hs : Tile leaves c s start) :
    ∃ o s', next s = ok (o, s') ∧ Next leaves c start o s' := by
  obtain ⟨o, p, q, t, e, h⟩ := next_loop_tile leaves 64 c s start (by scalar_tac) hs
  refine ⟨o, _, ?_, h⟩
  unfold merkle.mmr.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next
  simp [e]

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

theorem peaks_spec (p : U64) (n : Nat) (hn : n ≤ 2 ^ 62) (hp : p.val = mmr n) :
    ∃ s, peaks (at_ p) = ok s ∧ (∃ k, Walk k s) ∧ Tile n 63 s 0 := by
  unfold merkle.mmr.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPRangeInclusiveU32.peaks
    merkle.mmr.iterator.PeakIterator.new
  by_cases h0 : p = 0#u64
  · subst h0
    have hn0 : n = 0 := by
      have := le_mmr (n := n) (by omega)
      simp at hp; omega
    refine ⟨{ size := (0#u64, ()), node_pos := (0#u64, ()), two_h := 0#u64 }, ?_,
      ⟨0, Or.inl ⟨rfl, by simp⟩⟩, Or.inl ⟨by simp, hn0.symm⟩⟩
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
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have hz : mmr 0 = 0 := rfl
  refine ⟨{ size := (p, ()), node_pos := (pos, ()), two_h }, ?_, ⟨K + 1,
    Or.inr ⟨by omega, hL3, by simp [ht, h2], 0, n, hnL, ?_, hp0, hlt, ?_⟩⟩,
    Or.inr ⟨K, n, by omega, by omega, by simp [ht, h2], hnL, by omega, by simp, fun h => by omega,
      Or.inr (by simp), ?_, hlt, hp0, ?_⟩⟩
  rotate_left
  rotate_left
  rotate_left
  · simp only; omega
  · simp only; rw [hz]; omega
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
    obtain ⟨s, es, hs, -⟩ := Mmr.peaks_spec p leaves.val hn hp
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

theorem mmr_peaks_tile (input) : merkle.mmr.formal.claims.peaks_tile input = ok true := by
  obtain ⟨leaves⟩ := input
  unfold merkle.mmr.formal.claims.peaks_tile
  rw [Mmr.max_leaves]
  by_cases h : leaves > 4611686018427387904#u64
  · show (if leaves > 4611686018427387904#u64 then ok true else _) = ok true
    rw [if_pos h]
  show (if leaves > 4611686018427387904#u64 then ok true else _) = ok true
  rw [if_neg h]
  have hn : leaves.val ≤ 2 ^ 62 := by scalar_tac
  obtain ⟨p, ep, hp⟩ := Mmr.l2p_eq leaves hn
  obtain ⟨s, es, -, hs⟩ := Mmr.peaks_spec p leaves.val hn hp
  simp only [ep, es, Std.bind_ok, bind_tc_ok]
  unfold merkle.formal.environment.model.family.tiles
  refine tiles_spec _ _ () leaves (fun c s start => Mmr.Tile leaves.val c s start.val) ?_ 63 s 0#u64 _
    (by simp [merkle.MAX_PINNED_NODES]) (by simpa using hs)
  intro c s start hs
  obtain ⟨o, s', e, h0, h1⟩ := Mmr.next_tile leaves.val c s start.val hs
  refine ⟨o, s', e, fun h => UScalar.eq_of_val_eq (h0 h), ?_⟩
  rintro ⟨⟨q, ⟨⟩⟩, height⟩ ha
  obtain ⟨a1, a2, a3, a4, c', hc, ht⟩ := h1 _ ha
  simp only at a1 a2 a3 a4 ht
  obtain ⟨v, ev, hv⟩ := Mmr.node_some start height a1 a2 (by omega)
  have hvq : v = q := UScalar.eq_of_val_eq (by omega)
  have hw : 2 ^ height.val ≤ 2 ^ 62 := pow_le a1
  obtain ⟨w, ew, hwv⟩ := shl 1#u64 height (by omega) (by simp; omega)
  simp at hwv
  obtain ⟨x, ex, hx⟩ := checked_add_pow start.val height.val start w rfl hwv (by omega)
  refine ⟨c', x, hc, ?_, by rw [hx]; exact ht⟩
  have hb : ¬ height ≥ core.num.U64.BITS := by
    simp [core.num.U64.BITS]; omega
  simp only [merkle.mmr.formal.claims.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionFamilyU32OptionU64.call]
  show (if height ≥ core.num.U64.BITS then ok none else _) = _
  rw [if_neg hb]
  simp [ev, hvq, ew, ex]

theorem mmr_children_halve (input) : merkle.mmr.formal.claims.children_halve input = ok true := by
  obtain ⟨start, height⟩ := input
  unfold merkle.mmr.formal.claims.children_halve
  by_cases h0 : height = 0#u32
  · simp [h0]
  have h0' := ne_zero32 h0
  simp only [h0, ite_false]
  by_cases hd : height.val ≤ 62 ∧ 2 ^ height.val ∣ start.val ∧ start.val + 2 ^ height.val ≤ 2 ^ 62
  swap
  · have hn : ∃ o, merkle.mmr.formal.claims.terms.node (start, ()) height = ok o := by
      exact Mmr.node_returns start height
    obtain ⟨o, eo⟩ := hn
    cases o with
    | none => simp [eo]
    | some p => exact absurd (Mmr.node_inv start height p eo) hd
  obtain ⟨a1, a2, a3⟩ := hd
  obtain ⟨p, ep, hp⟩ := Mmr.node_some start height a1 a2 a3
  obtain ⟨g, hg⟩ : ∃ g, height.val = g + 1 := ⟨height.val - 1, by omega⟩
  rw [hg] at a1 a2 a3 hp
  have e1 := pow_succ2 g
  have e2 := pow_succ2 (g + 1)
  have e3 := pow_pos2 g
  have hle := ones_le_any start.val
  have hge : 2 ^ (g + 1) ≤ p.val := by unfold mmrNode at hp; omega
  obtain ⟨l, r, ec, hl, hr⟩ := Mmr.children_eq p height (by omega) (by rw [hg]; exact hge)
  rw [hg] at hl
  obtain ⟨i, ei, hi⟩ := sub height 1#u32 (by simp; omega)
  simp at hi
  have hi' : i.val = g := by omega
  obtain ⟨w, ew, hw⟩ := shl 1#u64 i (by omega) (by rw [hi']; simp; omega)
  rw [hi'] at hw; simp at hw
  obtain ⟨x, ex, hx⟩ := add start w (by rw [max64]; omega)
  have a2' : 2 ^ g ∣ start.val := (Nat.pow_dvd_pow 2 (by omega)).trans a2
  obtain ⟨u, eu, hu⟩ := Mmr.node_some start i (by omega) (by rw [hi']; exact a2') (by rw [hi']; omega)
  obtain ⟨v, ev, hv⟩ := Mmr.node_some x i (by omega)
    (by rw [hi', hx, hw]; exact Nat.dvd_add a2' (dvd_refl _)) (by rw [hi']; omega)
  have hb := ones_add_block (show g < 64 by omega) a2
  have hul : u = l := UScalar.eq_of_val_eq (by rw [hu, hl, hp, hi']; unfold mmrNode; omega)
  have hvr : v = r := UScalar.eq_of_val_eq (by rw [hv, hr, hp, hi', hx, hw]; unfold mmrNode; omega)
  simp [ep, ec, ei, ew, ex, eu, ev, hul, hvr]

theorem mmr_nodes_differ (input) : merkle.mmr.formal.claims.nodes_differ input = ok true := by
  obtain ⟨a, ha, b, hb⟩ := input
  unfold merkle.mmr.formal.claims.nodes_differ
  obtain ⟨o, eo⟩ := Mmr.node_returns a ha
  obtain ⟨q, eq⟩ := Mmr.node_returns b hb
  cases o with
  | none => simp [eo, eq]
  | some p =>
    cases q with
    | none => simp [eo, eq]
    | some q =>
      obtain ⟨a1, a2, a3⟩ := Mmr.node_inv a ha p eo
      obtain ⟨b1, b2, b3⟩ := Mmr.node_inv b hb q eq
      obtain ⟨p', ep, hp⟩ := Mmr.node_some a ha a1 a2 a3
      obtain ⟨q', eq', hq⟩ := Mmr.node_some b hb b1 b2 b3
      obtain rfl : p = Mmr.at_ p' := by rw [eo] at ep; simpa using ep
      obtain rfl : q = Mmr.at_ q' := by rw [eq] at eq'; simpa using eq'
      by_cases h : p' = q'
      · obtain ⟨h1, h2⟩ := mmrNode_inj a1 b1 a2 b2 (by rw [← hp, ← hq, h])
        simp [eo, eq, h, UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2]
      · have h' : ¬ p'.val = q'.val := fun e => h (UScalar.eq_of_val_eq e)
        simp [eo, eq, h, h']

end families
