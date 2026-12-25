import CommonwareStorageFamilies.Ops

/-! # The MMB meets the assumptions about a family

Proves the claims of `storage/src/merkle/mmb/formal/claims.rs`. `position_to_location` inverts
`location_to_position` (`p2l_spec`), so a node that `splits` accepts is born at a leaf `n` with
`Birth h n` (`splits_spec`). The children of a node are born at such leaves (`birth_children`), and so
is each peak: `PeakIterator` keeps its cursor at the multiple of `2 ^ r` that the digits of `n + 1`
above bit `r` give (`Walk`). Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result
open commonware_storage

namespace families
namespace Mmb

local notation "next" => merkle.mmb.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next
local notation "splits" => merkle.mmb.formal.claims.terms.splits
local notation "l2p" => merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.location_to_position
local notation "p2l" => merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.position_to_location
local notation "p2l_loop" => merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.position_to_location_loop

/-- The position and the location `v`. -/
abbrev at_ (v : U64) : merkle.position.Position merkle.mmb.Family := (v, ())
abbrev loc (v : U64) : merkle.location.Location merkle.mmb.Family := (v, ())

theorem log2_lt64 {n : Nat} (h : n < 2 ^ 64) : n.log2 < 64 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · exact (Nat.log2_lt (by omega)).mpr h

/-- A leaf whose position is below `2 ^ 63` is below `2 ^ 62 + 33`. -/
theorem leaf_bound {n : Nat} (h : mmb n ≤ 2 ^ 63) : n ≤ 2 ^ 62 + 32 := by
  by_contra hc
  have h1 := mmb_strictMono.monotone (show 2 ^ 62 + 33 ≤ n by omega)
  have h2 : mmb (2 ^ 62 + 33) = 2 ^ 63 + 4 := by
    unfold mmb
    have : (2 ^ 62 + 33 + 1).log2 = 62 := by
      rw [Nat.log2_eq_iff (by norm_num)]; constructor <;> norm_num
    rw [this]; norm_num
  omega

/-- The size of the largest MMB is `MAX_NODES`. -/
theorem size_max {n : Nat} (h : n ≤ 2 ^ 62 + 30) : mmb n ≤ 2 ^ 63 - 2 := by
  have h1 := mmb_strictMono.monotone h
  have h2 : mmb (2 ^ 62 + 30) = 2 ^ 63 - 2 := by
    unfold mmb
    have : (2 ^ 62 + 30 + 1).log2 = 62 := by
      rw [Nat.log2_eq_iff (by norm_num)]; constructor <;> norm_num
    rw [this]; norm_num
  omega

/-- `2 * n - ilog2(n + 1)`, as both functions compute it. -/
theorem size_ops (n : U64) (hn : n.val ≤ 2 ^ 62 + 33) :
    ∃ a b l p : U64, ∃ c : U32, 2#u64 * n = ok a ∧ n + 1#u64 = ok b ∧ core.num.U64.ilog2 b = ok c ∧
      l = UScalar.cast .U64 c ∧ a - l = ok p ∧ p.val = mmb n.val ∧ b.val = n.val + 1 := by
  obtain ⟨a, ea, ha⟩ := mul 2#u64 n (by rw [max64]; simp; omega)
  obtain ⟨b, eb, hb⟩ := add n 1#u64 (by rw [max64]; simp; omega)
  simp at ha hb
  obtain ⟨c, ec, hc⟩ := ilog2 b (by omega)
  have hl := log2_le_self n.val
  rw [hb] at hc
  obtain ⟨p, ep, hp⟩ := sub a (UScalar.cast .U64 c) (by simp; omega)
  simp at hp
  exact ⟨a, b, _, p, c, ea, eb, ec, rfl, ep, by unfold mmb; omega, hb⟩

theorem l2p_eq (n : U64) (hn : n.val ≤ 2 ^ 62 + 33) :
    ∃ p, l2p (n, ()) = ok (at_ p) ∧ p.val = mmb n.val := by
  obtain ⟨a, b, l, p, c, ea, eb, ec, rfl, ep, hp, _⟩ := size_ops n hn
  refine ⟨p, ?_, hp⟩
  unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.location_to_position
  simp [lift, ea, eb, ec, ep]

theorem p2l_loop_spec (pos : U64) (hpos : pos.val ≤ 2 ^ 63) (d : Nat) : ∀ n : U64,
    pos.val + 1 - n.val ≤ d → (∀ j < n.val, mmb j < pos.val) → n.val ≤ 2 ^ 62 + 33 →
    ∃ o, p2l_loop pos n = ok o ∧
      ((∃ m : U64, o = some (loc m) ∧ mmb m.val = pos.val) ∨ (o = none ∧ ∀ m, mmb m ≠ pos.val)) := by
  induction d with
  | zero =>
    intro n hd hlt hn
    exfalso
    have := hlt (n.val - 1) (by omega)
    have := le_mmb (n.val - 1)
    omega
  | succ d ih =>
    intro n hd hlt hn
    obtain ⟨a, b, l, p, c, ea, eb, ec, rfl, ep, hp, hb⟩ := size_ops n hn
    unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.position_to_location_loop
    rcases Nat.lt_trichotomy p.val pos.val with h | h | h
    · have hn' : n.val ≤ 2 ^ 62 + 32 := leaf_bound (by omega)
      have h1 : ¬ p = pos := by intro e; subst e; omega
      have h2 : ¬ p > pos := by scalar_tac
      have := le_mmb n.val
      obtain ⟨o, eo, ho⟩ := ih b (by omega) (fun j hj => by
        rcases Nat.lt_or_ge j n.val with hjn | hjn
        · exact hlt j hjn
        · have : j = n.val := by omega
          subst this; omega) (by omega)
      exact ⟨o, by simp [lift, ea, eb, ec, ep, h1, h2, Nat.not_lt.mpr h.le]; exact eo, ho⟩
    · have h1 : p = pos := by scalar_tac
      exact ⟨some (loc n), by simp [lift, ea, eb, ec, ep, h1], Or.inl ⟨n, rfl, by omega⟩⟩
    · have h1 : ¬ p = pos := by intro e; subst e; omega
      have h2 : p > pos := by scalar_tac
      refine ⟨none, by simp [lift, ea, eb, ec, ep, h1, h2, h, Nat.not_le.mpr h], Or.inr ⟨rfl, fun m hm => ?_⟩⟩
      rcases Nat.lt_or_ge m n.val with hmn | hmn
      · have := hlt m hmn; omega
      · have := mmb_strictMono.monotone hmn; omega

/-- `position_to_location` finds the leaf at a position, or that there is none. -/
theorem p2l_spec (pos : U64) (hpos : pos.val ≤ 2 ^ 63) :
    ∃ o, p2l (pos, ()) = ok o ∧
      ((∃ m : U64, o = some (loc m) ∧ mmb m.val = pos.val) ∨ (o = none ∧ ∀ m, mmb m ≠ pos.val)) := by
  obtain ⟨n, en, hn⟩ := half pos
  obtain ⟨i, ei, hi⟩ := add n 1#u64 (by rw [max64]; simp; omega)
  simp at hi
  obtain ⟨c, ec, hc⟩ := ilog2 i (by omega)
  have hc64 : i.val.log2 < 64 := log2_lt64 (by omega)
  obtain ⟨s, es, hs⟩ := add pos (UScalar.cast .U64 c) (by rw [max64]; simp; omega)
  simp at hs
  obtain ⟨n1, e1, h1⟩ := half s
  have hstart : ∀ j < n1.val, mmb j < pos.val := by
    intro j hj
    have hj' : j ≤ n1.val - 1 := by omega
    refine Nat.lt_of_le_of_lt (mmb_strictMono.monotone hj') ?_
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · have : i.val = 1 := by omega
      rw [this] at hc
      have : (1 : Nat).log2 = 0 := by decide
      omega
    · have h2 := log2_succ_le n.val
      have h3 := log2_mono (show n.val ≤ n1.val by omega)
      rw [hi] at hc
      unfold mmb
      rw [show n1.val - 1 + 1 = n1.val by omega]
      omega
  obtain ⟨o, eo, ho⟩ := p2l_loop_spec pos hpos _ n1 (le_refl _) hstart (by omega)
  refine ⟨o, ?_, ho⟩
  unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.position_to_location
  simp [lift, en, ei, ec, es, e1]
  exact eo

theorem p2l_some (n : Nat) (pos : U64) (h : pos.val = mmb n) (hpos : pos.val ≤ 2 ^ 63) :
    ∃ m : U64, p2l (pos, ()) = ok (some (loc m)) ∧ m.val = n := by
  obtain ⟨o, eo, ⟨m, rfl, hm⟩ | ⟨_, hm⟩⟩ := p2l_spec pos hpos
  · exact ⟨m, eo, mmb_strictMono.injective (by omega)⟩
  · exact absurd h.symm (hm n)

local notation "node" => merkle.mmb.formal.claims.terms.node

theorem max_leaves : merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_LEAVES
    = loc 4611686018427387934#u64 := by
  unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_LEAVES
  rfl

/-- The heights and first leaves of the nodes of valid MMBs. -/
def Dom (s h : Nat) : Prop :=
  h ≤ 62 ∧ 2 ^ h ∣ s ∧ if h = 0 then s < 2 ^ 62 + 30 else birthOf s h < 2 ^ 62 + 30

/-- `terms::node` gives the positions `mmbNode` of the nodes in `Dom`, and no others. -/
theorem node_eq (s : U64) (h : U32) :
    (Dom s.val h.val ∧ ∃ p, node (s, ()) h = ok (some (at_ p)) ∧ p.val = mmbNode s.val h.val) ∨
      (¬ Dom s.val h.val ∧ node (s, ()) h = ok none) := by
  unfold merkle.mmb.formal.claims.terms.node
  rw [max_leaves]
  by_cases h0 : h = 0#u32
  · subst h0
    by_cases h1 : s.val < 2 ^ 62 + 30
    · obtain ⟨p, ep, hp⟩ := l2p_eq s (by omega)
      have h1' : ¬ 4611686018427387934 ≤ s.val := by omega
      exact Or.inl ⟨⟨by simp, by simp, by simpa using h1⟩, p, by simp [h1', ep], by simp [mmbNode, hp]⟩
    · have h1' : 4611686018427387934 ≤ s.val := by omega
      exact Or.inr ⟨fun d => h1 (by simpa using d.2.2), by simp [h1']⟩
  have h0' := ne_zero32 h0
  by_cases h1 : h.val ≤ 62
  swap
  · have h1' : 62 < h.val := by omega
    exact Or.inr ⟨fun d => h1 d.1, by simp [h0, h1']⟩
  have h1' : ¬ 62 < h.val := by omega
  have hbirth : s.val ≤ birthOf s.val h.val := by
    have := pow_pos2 (h.val - 1); unfold birthOf; omega
  by_cases h2 : 4611686018427387934 ≤ s.val
  · refine Or.inr ⟨fun d => ?_, by simp [h0, h1', h2]⟩
    have := d.2.2; rw [if_neg h0'] at this; omega
  have hp : 2 ^ h.val ≤ 2 ^ 62 := pow_le h1
  have hp0 := pow_pos2 h.val
  obtain ⟨w, ew, hw⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at hw
  obtain ⟨m, em, hm⟩ := ex_of_spec (UScalar.rem_spec s (y := w) (by omega))
  by_cases h3 : m.val = 0
  swap
  · refine Or.inr ⟨fun d => h3 ?_, by simp [h0, h1', h2, ew, em, h3]⟩
    rw [hm, hw]; exact Nat.mod_eq_zero_of_dvd d.2.1
  have hd : 2 ^ h.val ∣ s.val := Nat.dvd_of_mod_eq_zero (by rw [← hw, ← hm]; exact h3)
  obtain ⟨g, eg, hg⟩ := sub h 1#u32 (by show 1 ≤ h.val; omega)
  simp at hg
  have p1 : 2 ^ (h.val - 1) ≤ 2 ^ 61 := pow_le (by omega)
  have p2 := pow_pos2 (h.val - 1)
  obtain ⟨d3, ed, hd3⟩ := shl 3#u64 g (by omega) (by rw [hg]; simp; omega)
  rw [hg] at hd3; simp at hd3
  obtain ⟨d2, ed2, hd2⟩ := sub d3 2#u64 (by simp; omega)
  simp at hd2
  obtain ⟨b, eb, hb⟩ := add s d2 (by rw [max64]; omega)
  have hbv : b.val = birthOf s.val h.val := by unfold birthOf; omega
  by_cases h4 : b.val < 2 ^ 62 + 30
  · obtain ⟨q, eq, hq⟩ := l2p_eq b (by omega)
    have hle : mmb b.val ≤ 2 * b.val := by unfold mmb; omega
    obtain ⟨p, ep, hpv⟩ := add q 1#u64 (by rw [max64]; simp; omega)
    simp at hpv
    have h4' : ¬ 4611686018427387934 ≤ b.val := by omega
    refine Or.inl ⟨⟨h1, hd, by rw [if_neg h0']; omega⟩, p, ?_, ?_⟩
    · simp [h0, h1', h2, ew, em, h3, eg, ed, ed2, eb, h4', eq, ep]
    · rw [hpv, hq, hbv]; simp [mmbNode, h0']
  · have h4' : 4611686018427387934 ≤ b.val := by omega
    refine Or.inr ⟨fun d => ?_, by simp [h0, h1', h2, ew, em, h3, eg, ed, ed2, eb, h4']⟩
    have := d.2.2; rw [if_neg h0'] at this; omega

theorem birth_two {h n : Nat} (b : Birth h n) : 1 ≤ n := by
  obtain ⟨_, k, hk⟩ := b
  have := pow_pos2 (h - 1); omega

/-- `splits` accepts the node that is born after the leaf `n`. -/
theorem splits_of_birth (p : U64) (h : U32) (n : Nat) (b : Birth h.val n) (hh : h.val ≤ 62)
    (hp : p.val = mmb n + 1) (hmax : p.val ≤ 2 ^ 63) : splits (p, ()) h = ok true := by
  obtain ⟨h1, k, hk⟩ := b
  have hn := leaf_bound (n := n) (by omega)
  have e1 : ¬ h = 0#u32 := by intro e; subst e; simp at h1
  have e2 : ¬ h > 62#u32 := by scalar_tac
  have e3 : ¬ p = 0#u64 := by intro e; subst e; simp at hp
  obtain ⟨m, em, hm⟩ := shl 1#u64 (63#u32) (by simp) (by simp)
  have em' : (1#u64 <<< 63#i32 : Result U64) = ok m := by
    obtain ⟨w, ew, hw, _⟩ := ex_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 63#i32 (by simp) (by simp))
    have : w = m := by
      apply UScalar.eq_of_val_eq; rw [hw, hm]; simp [IScalar.toNat, U64.size, U64.numBits]
    rw [ew, this]
  have hm' : m.val = 2 ^ 63 := by rw [hm]; simp
  have e4 : ¬ m.val < p.val := by omega
  have e2' : ¬ 62 < h.val := by omega
  obtain ⟨q, eq, hq⟩ := sub p 1#u64 (by show 1 ≤ p.val; omega)
  simp at hq
  obtain ⟨l, el, hl⟩ := p2l_some n q (by omega) (by omega)
  obtain ⟨b1, eb1, hb1⟩ := add l 2#u64 (by rw [max64]; simp; omega)
  obtain ⟨g, eg, hg⟩ := sub h 1#u32 (by show 1 ≤ h.val; omega)
  simp at hb1 hg
  have p1 : 2 ^ (h.val - 1) ≤ 2 ^ 61 := pow_le (by omega)
  have p2 : 2 ^ h.val ≤ 2 ^ 62 := pow_le hh
  have p3 := pow_pos2 h.val
  obtain ⟨dl, ed, hd⟩ := shl 3#u64 g (by omega) (by rw [hg]; simp; omega)
  rw [hg] at hd; simp at hd
  have e5 : dl.val ≤ b1.val := by omega
  obtain ⟨i4, e6, h4⟩ := sub b1 dl (by omega)
  obtain ⟨i5, e7, h5⟩ := shl 1#u64 h (by omega) (by simp; omega)
  simp at h5
  obtain ⟨i6, e8, h6⟩ := ex_of_spec (UScalar.rem_spec i4 (y := i5) (by omega))
  have h6' : i6 = 0#u64 := by
    have : i4.val = 2 ^ h.val * k := by omega
    rw [h5, this] at h6
    apply UScalar.eq_of_val_eq; rw [h6]; simp
  unfold merkle.mmb.formal.claims.terms.splits
  simp [e1, e2, e2', e3, em', e4, eq, el, eb1, eg, ed, e5, e6, e7, e8, h6']

/-- A node that `splits` accepts is born after a leaf `n` with `Birth h n`. -/
theorem birth_of_splits (p : U64) (h : U32) (hs : splits (p, ()) h ≠ ok false) :
    (∃ n, Birth h.val n ∧ h.val ≤ 62 ∧ p.val = mmb n + 1 ∧ p.val ≤ 2 ^ 63) := by
  by_contra hc
  apply hs
  unfold merkle.mmb.formal.claims.terms.splits
  by_cases e1 : h = 0#u32
  · simp [e1]
  by_cases e2 : h > 62#u32
  · simp [e1, e2]
  by_cases e3 : p = 0#u64
  · simp [e1, e2, e3]
  obtain ⟨m, em, hm, _⟩ := ex_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 63#i32 (by simp) (by simp))
  have hm' : m.val = 2 ^ 63 := by rw [hm]; simp [IScalar.toNat, U64.size, U64.numBits]
  by_cases e4 : m.val < p.val
  · simp [e1, e2, e3, em, e4, Nat.not_le.mpr e4]
  have h1 := ne_zero32 e1
  have h2 : h.val ≤ 62 := by scalar_tac
  have e2' : ¬ 62 < h.val := by omega
  have h3 : 0 < p.val := by
    rcases Nat.eq_zero_or_pos p.val with h | h
    · exact absurd (by scalar_tac) e3
    · exact h
  have h4 : p.val ≤ 2 ^ 63 := by scalar_tac
  obtain ⟨q, eq, hq⟩ := sub p 1#u64 (by show 1 ≤ p.val; omega)
  simp at hq
  obtain ⟨o, eo, ⟨l, rfl, hl⟩ | ⟨rfl, _⟩⟩ := p2l_spec q (by omega)
  · have hn := leaf_bound (n := l.val) (by omega)
    obtain ⟨b1, eb1, hb1⟩ := add l 2#u64 (by rw [max64]; simp; omega)
    obtain ⟨g, eg, hg⟩ := sub h 1#u32 (by show 1 ≤ h.val; omega)
    simp at hb1 hg
    have p1 : 2 ^ (h.val - 1) ≤ 2 ^ 61 := pow_le (by omega)
    have p2 : 2 ^ h.val ≤ 2 ^ 62 := pow_le h2
    have p3 := pow_pos2 h.val
    obtain ⟨dl, ed, hd⟩ := shl 3#u64 g (by omega) (by rw [hg]; simp; omega)
    rw [hg] at hd; simp at hd
    by_cases e5 : dl.val ≤ b1.val
    · have hge := e5
      obtain ⟨i4, e6, h4'⟩ := sub b1 dl hge
      obtain ⟨i5, e7, h5⟩ := shl 1#u64 h (by omega) (by simp; omega)
      simp at h5
      obtain ⟨i6, e8, h6⟩ := ex_of_spec (UScalar.rem_spec i4 (y := i5) (by omega))
      have h6' : ¬ i6 = 0#u64 := by
        intro e
        apply hc
        have h0 : i4.val % 2 ^ h.val = 0 := by rw [← h5, ← h6, e]; simp
        refine ⟨l.val, ⟨by omega, i4.val / 2 ^ h.val, ?_⟩, h2, by omega, h4⟩
        have := Nat.div_add_mod i4.val (2 ^ h.val)
        omega
      simp [e1, e2, e2', e3, em, e4, Nat.not_lt.mp e4, eq, eo, eb1, eg, ed, e5, e6, e7, e8, h6']
    · simp [e1, e2, e2', e3, em, e4, Nat.not_lt.mp e4, eq, eo, eb1, eg, ed, e5]
  · simp [e1, e2, e2', e3, em, e4, Nat.not_lt.mp e4, eq, eo]

theorem birthed (n : U64) (hn : n.val ≤ 2 ^ 62 + 32) (leaf : Bool) :
    ∃ p, merkle.mmb.iterator.birthed_node_pos (n, ()) leaf = ok (at_ p) ∧
      p.val = mmb n.val + if leaf then 0 else 1 := by
  obtain ⟨p, ep, hp⟩ := l2p_eq n (by omega)
  have hb : mmb n.val ≤ 2 * n.val := by unfold mmb; omega
  cases leaf with
  | true => exact ⟨p, by unfold merkle.mmb.iterator.birthed_node_pos; simp [ep], by simp [hp]⟩
  | false =>
    obtain ⟨q, eq, hq⟩ := add p 1#u64 (by rw [max64]; simp; omega)
    simp at hq
    exact ⟨q, by unfold merkle.mmb.iterator.birthed_node_pos; simp [ep, eq], by simp [hq, hp]⟩

/-- The children of the node born after the leaf `n`. -/
theorem children_spec (p : U64) (h : U32) (n : Nat) (b : Birth h.val n) (hh : h.val ≤ 62)
    (hp : p.val = mmb n + 1) (hmax : p.val ≤ 2 ^ 63) :
    ∃ l r, merkle.mmb.iterator.children (p, ()) h = ok (at_ l, at_ r) ∧
      (h.val ≠ 1 → l.val = mmb (n - 3 * 2 ^ (h.val - 2)) + 1 ∧ r.val = mmb (n - 2 ^ (h.val - 2)) + 1) ∧
      (h.val = 1 → l.val = mmb (n - 1) ∧ r.val = mmb n) := by
  have h1 : 1 ≤ h.val := b.1
  have hn1 := birth_two b
  have hn := leaf_bound (n := n) (by omega)
  have hle := le_mmb n
  have g1 : h > 0#u32 := by scalar_tac
  -- The node is not a leaf, and the position before it is the leaf n.
  have hparent : ∃ m : U64, merkle.mmb.iterator.parent_birth_leaf (p, ()) = ok (some (loc m)) ∧ m.val = n := by
    obtain ⟨q, eq, hq⟩ := sub p 1#u64 (by show 1 ≤ p.val; omega)
    simp at hq
    obtain ⟨m, em, hm⟩ := p2l_some n q (by omega) (by omega)
    refine ⟨m, ?_, hm⟩
    have hnone : p2l (p, ()) = ok none := by
      obtain ⟨o, eo, ⟨m, _, hm⟩ | ⟨rfl, _⟩⟩ := p2l_spec p hmax
      · exfalso
        have hs := mmb_succ_of_birth b
        rcases Nat.lt_or_ge m.val (n + 1) with hlt | hge
        · have := mmb_strictMono.monotone (show m.val ≤ n by omega); omega
        · have := mmb_strictMono.monotone hge; omega
      · exact eo
    have h2 : ¬ p.val < 2 := by omega
    unfold merkle.mmb.iterator.parent_birth_leaf
    have h2'' : 1 < p.val := by omega
    simp [h2, h2'', hnone, eq, em]
  obtain ⟨m, em, hm⟩ := hparent
  unfold merkle.mmb.iterator.children
  by_cases h2 : h = 1#u32
  · obtain ⟨l, el, hl⟩ := sub m 1#u64 (by show 1 ≤ m.val; omega)
    simp at hl
    obtain ⟨pl, epl, hpl⟩ := birthed l (by omega) true
    obtain ⟨pr, epr, hpr⟩ := birthed m (by omega) true
    refine ⟨pl, pr, ?_, by intro hc; exact absurd (by rw [h2]; simp) hc,
      fun _ => ⟨by rw [hpl, hl, hm]; simp, by rw [hpr, hm]; simp⟩⟩
    subst h2
    have ec : merkle.mmb.iterator.child_leaves (loc m) 1#u32 = ok (loc l, loc m) := by
      unfold merkle.mmb.iterator.child_leaves; simp [el]
    simp [massert, em, core.option.Option.expect, Result.ofOption, ec, epl, epr]
  · have h2' : h.val ≠ 1 := by intro e; apply h2; scalar_tac
    obtain ⟨b1, b2, b3⟩ := birth_children b (by omega)
    obtain ⟨g, eg, hg⟩ := sub h 2#u32 (by show 2 ≤ h.val; omega)
    simp at hg
    have p1 : 2 ^ (h.val - 2) ≤ 2 ^ 60 := pow_le (by omega)
    obtain ⟨base, eb, hb⟩ := shl 1#u64 g (by omega) (by rw [hg]; simp; omega)
    rw [hg] at hb; simp at hb
    obtain ⟨t, et, ht⟩ := mul 3#u64 base (by rw [max64]; simp; omega)
    simp at ht
    obtain ⟨l, el, hl⟩ := sub m t (by omega)
    obtain ⟨r, er, hr⟩ := sub m base (by omega)
    obtain ⟨pl, epl, hpl⟩ := birthed l (by omega) false
    obtain ⟨pr, epr, hpr⟩ := birthed r (by omega) false
    have ec : merkle.mmb.iterator.child_leaves (loc m) h = ok (loc l, loc r) := by
      unfold merkle.mmb.iterator.child_leaves; simp [h2, eg, eb, et, el, er]
    have g1' : 0 < h.val := h1
    refine ⟨pl, pr, ?_, fun _ => ⟨?_, ?_⟩, fun hc => absurd hc h2'⟩
    · simp [massert, g1, g1', em, core.option.Option.expect, Result.ofOption, h2, ec, epl, epr]
    · rw [hpl, show l.val = n - 3 * 2 ^ (h.val - 2) by omega]; simp
    · rw [hpr, show r.val = n - 2 ^ (h.val - 2) by omega]; simp

/-- What `PeakIterator` keeps for the size of `n` leaves: with `r` peaks left, its cursor is past
the leaves of the digits of `n + 1` from bit `r` on. -/
def Walk (n : Nat) (s : merkle.mmb.iterator.PeakIterator) : Prop :=
  s.n.1.val = n ∧ s.remaining.val ≤ 62 ∧
  (0 < s.remaining.val → s.current_i.val = s.remaining.val - 1) ∧ 2 ^ s.remaining.val ≤ n + 1 ∧
    s.start_leaf_cursor.1.val = 2 ^ s.remaining.val * ((n + 1) / 2 ^ s.remaining.val - 1)

/-- A step of the iterator yields the node of the leaves that follow those passed. -/
def Next (n : Nat) (s s' : merkle.mmb.iterator.PeakIterator)
    (a : merkle.position.Position merkle.mmb.Family × U32) : Prop :=
  Dom s.start_leaf_cursor.1.val a.2.val ∧ a.1.1.val = mmbNode s.start_leaf_cursor.1.val a.2.val ∧
    s.remaining.val = s'.remaining.val + 1 ∧ s.start_leaf_cursor.1.val + 2 ^ a.2.val ≤ n + 1 ∧
    s'.start_leaf_cursor.1.val = s.start_leaf_cursor.1.val + 2 ^ a.2.val

def Yields (a : merkle.position.Position merkle.mmb.Family × U32) : Prop :=
  a.2.val = 0 ∨ splits a.1 a.2 = ok true

/-- One digit `b` of `N = n + 1` moves the cursor from the multiple of `2 ^ (i + 1)` to that of `2 ^ i`. -/
theorem cursor_step (N i : Nat) (hq : 2 ^ (i + 1) ≤ N) :
    2 ^ (i + 1) * (N / 2 ^ (i + 1) - 1) + 2 ^ (i + N / 2 ^ i % 2) = 2 ^ i * (N / 2 ^ i - 1) := by
  have h1 := pow_succ2 i
  have h2 : N / 2 ^ (i + 1) = N / 2 ^ i / 2 := by rw [h1, Nat.mul_comm, Nat.div_div_eq_div_mul]
  have h3 : 1 ≤ N / 2 ^ (i + 1) := (Nat.one_le_div_iff (pow_pos2 _)).mpr hq
  obtain ⟨q, hqq⟩ : ∃ q, N / 2 ^ i / 2 = q + 1 := ⟨N / 2 ^ i / 2 - 1, by omega⟩
  have h4 := Nat.div_add_mod (N / 2 ^ i) 2
  rw [h2, hqq, h1]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ i) with hb | hb
  · rw [hb, show N / 2 ^ i - 1 = 2 * q + 1 by omega]; simp only [Nat.add_zero, Nat.add_sub_cancel]; ring
  · rw [hb, show N / 2 ^ i - 1 = 2 * q + 2 by omega, pow_succ2]; simp only [Nat.add_sub_cancel]; ring

theorem next_spec (n : Nat) (hn : n ≤ 2 ^ 62 + 30) (s) (hs : Walk n s) :
    ∃ o s', next s = ok (o, s') ∧ Walk n s' ∧ (∀ a, o = some a → Yields a) ∧
      (o = none → s.start_leaf_cursor.1.val = n) ∧ ∀ a, o = some a → Next n s s' a := by
  obtain ⟨⟨nv, _⟩, cur, rem, ⟨c, _⟩⟩ := s
  obtain ⟨h1, h2, h3, h5, h6⟩ := hs
  simp only at h1 h2 h3 h5 h6
  unfold merkle.mmb.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32.next
  by_cases h0 : rem = 0#u32
  · refine ⟨none, ⟨loc nv, cur, rem, loc c⟩, by simp [h0], ⟨h1, h2, h3, h5, h6⟩, by simp, fun _ => ?_, by simp⟩
    subst h0; simp at h6; exact h6
  have h0' := ne_zero32 h0
  have h4 := h3 (by omega)
  obtain ⟨i, hi⟩ : ∃ i, rem.val = i + 1 := ⟨rem.val - 1, by omega⟩
  rw [hi] at h5 h6
  have hcur : cur.val = i := by omega
  have p0 := pow_pos2 i
  have p1 := pow_succ2 i
  have p2 : 2 ^ (i + 1) ≤ 2 ^ 62 := pow_le (by omega)
  -- The height is i plus the digit i of n + 1.
  obtain ⟨N, eN, hN⟩ := add nv 1#u64 (by rw [max64]; simp; omega)
  simp at hN
  obtain ⟨d, ed, hd⟩ := shr N cur (by omega)
  rw [hN, h1, hcur] at hd
  have hb : (d &&& 1#u64).val = (n + 1) / 2 ^ i % 2 := by
    rw [UScalar.val_and]; simp [Nat.and_one_is_mod, hd]
  obtain ⟨H, eH, hH⟩ := add (UScalar.cast .U64 cur) (d &&& 1#u64) (by rw [max64, hb]; simp; omega)
  rw [hb, cast32_64, hcur] at hH
  have hb2 : (n + 1) / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hHi : H.val ≤ i + 1 := by omega
  have p3 : 2 ^ H.val ≤ 2 ^ (i + 1) := pow_le hHi
  obtain ⟨L, eL, hL⟩ := shl 1#u64 H (by omega) (by simp; omega)
  simp at hL
  have step := cursor_step (n + 1) i h5
  rw [← h6, ← hH, ← hL] at step
  -- The cursor stays 2 ^ i leaves before n + 1.
  have hle : 2 ^ i * ((n + 1) / 2 ^ i - 1) + 2 ^ i ≤ n + 1 := by
    have h7 : 2 ^ i * ((n + 1) / 2 ^ i) ≤ n + 1 := Nat.mul_div_le _ _
    have h8 : 1 ≤ (n + 1) / 2 ^ i := (Nat.one_le_div_iff p0).mpr (by omega)
    have h9 : 2 ^ i * ((n + 1) / 2 ^ i - 1) + 2 ^ i = 2 ^ i * ((n + 1) / 2 ^ i) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ h8
    omega
  obtain ⟨c', ec, hc'⟩ := add c L (by rw [max64]; omega)
  have hLpos : 0 < L.val := by rw [hL]; exact pow_pos2 _
  obtain ⟨last, el, hlast⟩ := sub c' 1#u64 (by show 1 ≤ c'.val; omega)
  simp at hlast
  obtain ⟨rem', er, hrem⟩ := sub rem 1#u32 (by show 1 ≤ rem.val; omega)
  simp at hrem
  have hH32 : (UScalar.cast .U32 H).val = H.val := cast64_32 H (by omega)
  -- The peak is born 2 ^ (H - 1) - 1 leaves after its last leaf.
  have hbirth : ∃ (birth : U64) (p : U64),
      merkle.mmb.iterator.peak_birth_leaf (loc last) (UScalar.cast .U32 H) = ok (loc birth) ∧
      merkle.mmb.iterator.birthed_node_pos (loc birth) (decide (H = 0#u64)) = ok (at_ p) ∧
      (H.val ≠ 0 → Birth H.val birth.val ∧ birth.val + 1 ≤ n ∧ p.val = mmb birth.val + 1) ∧
      (H.val = 0 → p.val = mmb c.val) ∧ (H.val ≠ 0 → birth.val = birthOf c.val H.val) := by
    by_cases hz : H = 0#u64
    · have hz' : (UScalar.cast .U32 H) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [hH32, hz]; rfl
      obtain ⟨p, ep, hp⟩ := birthed last (by omega) true
      have hL1 : L.val = 1 := by rw [hL, hz]; rfl
      refine ⟨last, p, ?_, by simpa [hz] using ep, fun h => absurd (by rw [hz]; rfl) h,
        fun _ => by rw [hp, show last.val = c.val by omega]; simp, fun h => absurd (by rw [hz]; rfl) h⟩
      unfold merkle.mmb.iterator.peak_birth_leaf
      show (if (UScalar.cast .U32 H) = 0#u32 then ok (loc last) else _) = _
      rw [if_pos hz']
    · have hz1 : H.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hz' : ¬ (UScalar.cast .U32 H) = 0#u32 := by
        intro e; rw [e] at hH32; simp at hH32; omega
      obtain ⟨g, eg, hg⟩ := sub (UScalar.cast .U32 H) 1#u32 (by show 1 ≤ (UScalar.cast .U32 H).val; omega)
      simp only [hH32] at hg
      have hg' : g.val = H.val - 1 := hg
      have p4 : 2 ^ (H.val - 1) ≤ 2 ^ i := pow_le (by omega)
      have p5 := pow_pos2 (H.val - 1)
      have p6 : 2 ^ H.val = 2 * 2 ^ (H.val - 1) := by
        rw [← pow_succ2, show H.val - 1 + 1 = H.val by omega]
      obtain ⟨t, et, ht⟩ := shl 1#u64 g (by omega) (by rw [hg']; simp; omega)
      rw [hg'] at ht; simp at ht
      obtain ⟨u, eu, hu⟩ := add last t (by rw [max64]; omega)
      obtain ⟨birth, eb, hbv⟩ := sub u 1#u64 (by show 1 ≤ u.val; omega)
      simp at hbv
      obtain ⟨p, ep, hp⟩ := birthed birth (by omega) false
      refine ⟨birth, p, ?_, by simpa [hz] using ep, fun _ => ⟨⟨by omega, ?_⟩, by omega, by simpa using hp⟩,
        fun h => absurd h hz1, fun _ => by unfold birthOf; omega⟩
      · unfold merkle.mmb.iterator.peak_birth_leaf; simp [hz', eg, et, eu, eb]
      · refine ⟨2 ^ (i + 1 - H.val) * ((n + 1) / 2 ^ (i + 1) - 1), ?_⟩
        rw [← Nat.mul_assoc, ← pow_add, show H.val + (i + 1 - H.val) = i + 1 by omega, ← h6]
        omega
  obtain ⟨birth, p, ebl, ebp, hbp, hp0, hbv⟩ := hbirth
  refine ⟨some (at_ p, UScalar.cast .U32 H),
    ⟨loc nv, core.num.U32.wrapping_sub cur 1#u32, rem', loc c'⟩, ?_, ⟨h1, by simp only; omega, ?_⟩, ?_,
    by simp, ?_⟩
  · simp [h0, lift, eN, ed, eH, eL, ec, el, er, ebl, ebp]
  · simp only
    have hri : rem'.val = i := by omega
    rw [hri]
    refine ⟨fun hr => ?_, by omega, by omega⟩
    rw [wrapping_pred cur (by omega)]; omega
  · intro a ha
    obtain rfl := Option.some.inj ha
    by_cases hz : H.val = 0
    · exact Or.inl (by simp only; omega)
    · obtain ⟨b1, b2, b3⟩ := hbp hz
      refine Or.inr (splits_of_birth p _ birth.val (by rw [hH32]; exact b1) (by rw [hH32]; omega) b3 ?_)
      have : mmb birth.val ≤ 2 * birth.val := by unfold mmb; omega
      have h7 := mmb_strictMono.monotone b2
      have h8 := mmb_lt_succ birth.val
      have h9 := size_max hn
      omega
  · intro a ha
    obtain rfl := Option.some.inj ha
    have hdvd : 2 ^ H.val ∣ c.val := by
      rw [h6]; exact (Nat.pow_dvd_pow 2 hHi).trans (Dvd.intro _ rfl)
    simp only [Next, hH32]
    have hkey : Dom c.val H.val ∧ p.val = mmbNode c.val H.val := by
      by_cases hz : H.val = 0
      · have hp0 := hp0 hz
        exact ⟨⟨by omega, hdvd, by rw [if_pos hz]; omega⟩, by rw [hp0]; simp [mmbNode, hz]⟩
      · obtain ⟨b1, b2, b3⟩ := hbp hz
        have hbv := hbv hz
        exact ⟨⟨by omega, hdvd, by rw [if_neg hz]; omega⟩, by rw [b3, hbv]; simp [mmbNode, hz]⟩
    exact ⟨hkey.1, hkey.2, by omega, by omega, by omega⟩

theorem peaks_spec (p : U64) (n : Nat) (hn : n ≤ 2 ^ 62 + 30) (hp : p.val = mmb n) :
    ∃ s, merkle.mmb.formal.environment.harness.peaks (at_ p) = ok s ∧ Walk n s ∧
      s.start_leaf_cursor.1.val = 0 := by
  have hmax := size_max hn
  obtain ⟨m, em, hm⟩ := p2l_some n p hp (by omega)
  have hN : merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_NODES
      = at_ 9223372036854775806#u64 := by
    unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_NODES
    rfl
  have hle : p.val ≤ 9223372036854775806 := by omega
  have key : merkle.mmb.formal.environment.harness.peaks (at_ p) =
      merkle.mmb.iterator.PeakIterator.of_leaves_for_formal (loc m) := by
    unfold merkle.mmb.formal.environment.harness.peaks
    rw [hN]
    simp [massert, hle, em]
  rw [key]
  unfold merkle.mmb.iterator.PeakIterator.of_leaves_for_formal
  by_cases h0 : m = 0#u64
  · refine ⟨⟨loc 0#u64, 0#u32, 0#u32, loc 0#u64⟩, ?_, ⟨by rw [← hm, h0], by simp, by simp, by simp, by rw [← hm, h0]; simp⟩, by simp⟩
    simp [h0, merkle.mmb.iterator.PeakIterator.Insts.CoreDefaultDefault.default]
    rfl
  · have h0' : 0 < m.val := by
      rcases Nat.eq_zero_or_pos m.val with h | h
      · exact absurd (by scalar_tac) h0
      · exact h
    obtain ⟨N, eN, hNv⟩ := add m 1#u64 (by rw [max64]; simp; omega)
    simp at hNv
    obtain ⟨c, ec, hc⟩ := ilog2 N (by omega)
    rw [hNv, hm] at hc
    have h1 : 2 ^ (n + 1).log2 ≤ n + 1 := Nat.log2_self_le (by omega)
    have h2 : n + 1 < 2 ^ ((n + 1).log2 + 1) := Nat.lt_log2_self
    have h3 : 1 ≤ (n + 1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have h4 : (n + 1).log2 < 63 := (Nat.log2_lt (by omega)).mpr (by omega)
    obtain ⟨d, ed, hd⟩ := sub c 1#u32 (by show 1 ≤ c.val; omega)
    simp at hd
    refine ⟨⟨loc m, d, c, loc 0#u64⟩, by simp [h0, eN, ec, ed], ⟨hm, by simp only; omega, fun _ => hd,
      by simp only; rw [hc]; exact h1, ?_⟩, by simp⟩
    have : (n + 1) / 2 ^ (n + 1).log2 = 1 := by
      rw [pow_succ2] at h2
      apply Nat.div_eq_of_lt_le <;> omega
    simp only
    rw [hc, this]; simp

end Mmb

theorem mmb_peaks_split (input) : merkle.mmb.formal.claims.peaks_split input = ok true := by
  obtain ⟨leaves, index⟩ := input
  unfold merkle.mmb.formal.claims.peaks_split
  have hM : merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_LEAVES
      = Mmb.loc 4611686018427387934#u64 := by
    unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.MAX_LEAVES
    rfl
  by_cases h : leaves > 4611686018427387934#u64
  · rw [hM]
    show (if leaves > 4611686018427387934#u64 then ok true else _) = ok true
    rw [if_pos h]
  · have hn : leaves.val ≤ 2 ^ 62 + 30 := by scalar_tac
    obtain ⟨p, ep, hp⟩ := Mmb.l2p_eq leaves (by omega)
    obtain ⟨s, es, hs, -⟩ := Mmb.peaks_spec p leaves.val hn hp
    obtain ⟨o, eo, ho⟩ := nth_spec
      merkle.mmb.iterator.PeakIterator.Insts.CoreIterTraitsIteratorIteratorPairPositionFamilyU32
      (Mmb.Walk leaves.val) Mmb.Yields (fun s hs => by
        obtain ⟨o, s', h1, h2, h3, -⟩ := Mmb.next_spec leaves.val hn s hs; exact ⟨o, s', h1, h2, h3⟩) index.val s index rfl hs
    rw [hM]
    show (if leaves > 4611686018427387934#u64 then ok true else _) = ok true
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

theorem mmb_children_split (input) : merkle.mmb.formal.claims.children_split input = ok true := by
  obtain ⟨p, h⟩ := input
  unfold merkle.mmb.formal.claims.children_split
  by_cases h0 : h = 0#u32
  · simp [h0]
  by_cases hs : merkle.mmb.formal.claims.terms.splits (Mmb.at_ p) h = ok false
  · simp [h0, hs]
  · obtain ⟨n, b, h1, h2, h3⟩ := Mmb.birth_of_splits p h hs
    have hs' := Mmb.splits_of_birth p h n b h1 h2 h3
    obtain ⟨l, r, ec, hc, -⟩ := Mmb.children_spec p h n b h1 h2 h3
    have ec' : merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.children
        (Mmb.at_ p) h = ok (Mmb.at_ l, Mmb.at_ r) := by
      unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.children
      exact ec
    by_cases h4 : h = 1#u32
    · subst h4; simp [hs', ec']
    · have h4' : h.val ≠ 1 := by intro e; apply h4; scalar_tac
      have h5 := b.1
      obtain ⟨hl, hr⟩ := hc h4'
      obtain ⟨_, b2, b3⟩ := birth_children b (by omega)
      obtain ⟨i, ei, hi⟩ := sub h 1#u32 (by show 1 ≤ h.val; omega)
      have hi' : i.val = h.val - 1 := hi
      have m1 := mmb_strictMono.monotone (show n - 3 * 2 ^ (h.val - 2) ≤ n by omega)
      have m2 := mmb_strictMono.monotone (show n - 2 ^ (h.val - 2) ≤ n by omega)
      have s1 := Mmb.splits_of_birth l i _ (by rw [hi']; exact b2) (by omega) hl (by omega)
      have s2 := Mmb.splits_of_birth r i _ (by rw [hi']; exact b3) (by omega) hr (by omega)
      simp [h0, hs', ec', h4, ei, s1, s2]

theorem mmb_peaks_tile (input) : merkle.mmb.formal.claims.peaks_tile input = ok true := by
  obtain ⟨leaves⟩ := input
  unfold merkle.mmb.formal.claims.peaks_tile
  rw [Mmb.max_leaves]
  by_cases h : leaves > 4611686018427387934#u64
  · show (if leaves > 4611686018427387934#u64 then ok true else _) = ok true
    rw [if_pos h]
  show (if leaves > 4611686018427387934#u64 then ok true else _) = ok true
  rw [if_neg h]
  have hn : leaves.val ≤ 2 ^ 62 + 30 := by scalar_tac
  obtain ⟨p, ep, hp⟩ := Mmb.l2p_eq leaves (by omega)
  obtain ⟨s, es, hs, hs0⟩ := Mmb.peaks_spec p leaves.val hn hp
  simp only [ep, es, Std.bind_ok, bind_tc_ok]
  unfold merkle.formal.environment.model.family.tiles
  refine tiles_spec _ _ () leaves (fun c s start => Mmb.Walk leaves.val s ∧ c = s.remaining.val ∧
    start.val = s.start_leaf_cursor.1.val) ?_ s.remaining.val s 0#u64 _
    (by have := hs.2.1; simp [merkle.MAX_PINNED_NODES]; omega) ⟨hs, rfl, by rw [hs0]; rfl⟩
  rintro c s start ⟨hs, rfl, hstart⟩
  obtain ⟨o, s', e, hs', -, h0, h1⟩ := Mmb.next_spec leaves.val hn s hs
  refine ⟨o, s', e, fun h => UScalar.eq_of_val_eq (hstart.trans (h0 h)), ?_⟩
  rintro ⟨⟨q, ⟨⟩⟩, height⟩ ha
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 _ ha
  rw [← hstart] at a1 a2 a4 a5
  simp only at a1 a2 a4 a5
  rcases Mmb.node_eq start height with ⟨-, v, ev, hv⟩ | ⟨hd, -⟩
  swap
  · exact absurd a1 hd
  have hvq : v = q := UScalar.eq_of_val_eq (by omega)
  have hh := a1.1
  have hw : 2 ^ height.val ≤ 2 ^ 62 := pow_le hh
  obtain ⟨w, ew, hwv⟩ := shl 1#u64 height (by omega) (by simp; omega)
  simp at hwv
  obtain ⟨x, ex, hx⟩ := checked_add_pow start.val height.val start w rfl hwv (by omega)
  refine ⟨_, x, a3, ?_, hs', rfl, by rw [hx, a5]⟩
  have hb : ¬ height ≥ core.num.U64.BITS := by
    simp [core.num.U64.BITS]; omega
  simp only [merkle.mmb.formal.claims.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionFamilyU32OptionU64.call]
  show (if height ≥ core.num.U64.BITS then ok none else _) = _
  rw [if_neg hb]
  simp [ev, hvq, ew, ex]

theorem mmb_children_halve (input) : merkle.mmb.formal.claims.children_halve input = ok true := by
  obtain ⟨start, height⟩ := input
  unfold merkle.mmb.formal.claims.children_halve
  by_cases h0 : height = 0#u32
  · simp [h0]
  have h0' := ne_zero32 h0
  rcases Mmb.node_eq start height with ⟨hd, p, ep, hp⟩ | ⟨-, en⟩
  swap
  · simp [h0, en]
  obtain ⟨a1, a2, a3⟩ := hd
  rw [if_neg h0'] at a3
  have hbirth := birth_birthOf (show 1 ≤ height.val by omega) a2
  simp only [mmbNode, h0', ite_false] at hp
  have hmax : p.val ≤ 2 ^ 63 := by
    have := mmb_strictMono.monotone (show birthOf start.val height.val + 1 ≤ 2 ^ 62 + 30 by omega)
    have := mmb_lt_succ (birthOf start.val height.val)
    have := Mmb.size_max (n := 2 ^ 62 + 30) (le_refl _)
    omega
  obtain ⟨l, r, ec, hc, hc1⟩ := Mmb.children_spec p height _ hbirth a1 hp hmax
  have ec' : merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.children
      (Mmb.at_ p) height = ok (Mmb.at_ l, Mmb.at_ r) := by
    unfold merkle.mmb.Family.Insts.Commonware_storageMerkleFamilyPeakIteratorPIntoIterU32.children
    exact ec
  obtain ⟨g, hg⟩ : ∃ g, height.val = g + 1 := ⟨height.val - 1, by omega⟩
  rw [hg] at a1 a2 a3 hc hc1
  have e1 := pow_succ2 g
  have e3 := pow_pos2 g
  have hgp : 2 ^ g ≤ 2 ^ 61 := pow_le (by omega)
  obtain ⟨i, ei, hi⟩ := sub height 1#u32 (by simp; omega)
  simp at hi
  have hi' : i.val = g := by omega
  obtain ⟨w, ew, hw⟩ := shl 1#u64 i (by omega) (by rw [hi']; simp; omega)
  rw [hi'] at hw; simp at hw
  simp only [birthOf, Nat.add_sub_cancel] at a3 hc hc1
  obtain ⟨x, ex, hx⟩ := add start w (by rw [max64]; omega)
  have a2' : 2 ^ g ∣ start.val := (Nat.pow_dvd_pow 2 (by omega)).trans a2
  have a2x : 2 ^ g ∣ x.val := by rw [hx, hw]; exact Nat.dvd_add a2' (dvd_refl _)
  have key : Mmb.Dom start.val g ∧ Mmb.Dom x.val g ∧ mmbNode start.val g = l.val ∧
      mmbNode x.val g = r.val := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      obtain ⟨hl, hr⟩ := hc1 rfl
      simp only [pow_zero] at *
      refine ⟨⟨by omega, by simp, by simp; omega⟩, ⟨by omega, by simp, by simp; omega⟩, ?_, ?_⟩
      · rw [hl]; simp only [mmbNode, ite_true]; congr 1
      · rw [hr]; simp only [mmbNode, ite_true]; congr 1; omega
    · obtain ⟨f, rfl⟩ : ∃ f, g = f + 1 := ⟨g - 1, by omega⟩
      obtain ⟨hl, hr⟩ := hc (by omega)
      have e4 := pow_succ2 f
      have e5 := pow_pos2 f
      simp only [show f + 1 + 1 - 2 = f by omega] at hl hr
      refine ⟨⟨by omega, a2', ?_⟩, ⟨by omega, a2x, ?_⟩, ?_, ?_⟩
      · rw [if_neg (by omega)]; simp only [birthOf, Nat.add_sub_cancel]; omega
      · rw [if_neg (by omega)]; simp only [birthOf, Nat.add_sub_cancel]; omega
      · rw [hl]; simp only [mmbNode, birthOf, Nat.add_sub_cancel, show ¬ f + 1 = 0 by omega, ite_false]
        congr 2; omega
      · rw [hr]; simp only [mmbNode, birthOf, Nat.add_sub_cancel, show ¬ f + 1 = 0 by omega, ite_false]
        congr 2; omega
  obtain ⟨d1, d2, k1, k2⟩ := key
  rw [← hi'] at d1 d2 k1 k2
  rcases Mmb.node_eq start i with ⟨-, u, eu, hu⟩ | ⟨hd, -⟩
  swap
  · exact absurd d1 hd
  rcases Mmb.node_eq x i with ⟨-, v, ev, hv⟩ | ⟨hd, -⟩
  swap
  · exact absurd d2 hd
  have hul : u = l := UScalar.eq_of_val_eq (by omega)
  have hvr : v = r := UScalar.eq_of_val_eq (by omega)
  simp [h0, ep, ec', ei, ew, ex, eu, ev, hul, hvr]

theorem mmb_nodes_differ (input) : merkle.mmb.formal.claims.nodes_differ input = ok true := by
  obtain ⟨a, ha, b, hb⟩ := input
  unfold merkle.mmb.formal.claims.nodes_differ
  rcases Mmb.node_eq a ha with ⟨⟨-, a2, -⟩, p, ep, hp⟩ | ⟨-, ep⟩ <;>
    rcases Mmb.node_eq b hb with ⟨⟨-, b2, -⟩, q, eq, hq⟩ | ⟨-, eq⟩
  · by_cases h : p = q
    · obtain ⟨h1, h2⟩ := mmbNode_inj a2 b2 (by rw [← hp, ← hq, h])
      simp [ep, eq, h, UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2]
    · have h' : ¬ p.val = q.val := fun e => h (UScalar.eq_of_val_eq e)
      simp [ep, eq, h, h']
  all_goals simp [ep, eq]

end families
