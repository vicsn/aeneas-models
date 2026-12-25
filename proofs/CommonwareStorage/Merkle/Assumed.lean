module

public import CommonwareStorage.Gen.Funs

/-! # What the claims assume of a family

`claim%` grants for a family only the assumptions of `AssumedFamily`
(`storage/src/merkle/formal/environment/model/family.rs`): its constants, that a valid leaf count has a
size whose peaks are nodes (`peaks_split`) that tile the leaves (`peaks_tile`), that the children of a
node are nodes (`children_split`) that halve its leaves (`children_halve`), and that no two nodes share a
position (`nodes_differ`). Here a node is a position and a height that `splits` accepts, or a leaf
(`IsNode`), and `Iter n it` says that the next `n` items of the iterator `it` of peaks are nodes. The
proofs about production's verifiers carry `IsNode` down from the peaks, since outside its domain a
family may panic. Checked; nothing here is trusted. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.assumed

/-- The trait `AssumedFamily`. -/
abbrev AF := @merkle.formal.environment.model.family.AssumedFamily

universe u v

variable {F PT NT PHT : Type _}

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

local notation "NX" AI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst
      (merkle.formal.environment.model.family.AssumedFamily.FamilyInst AI))

/-- What `claim%` grants for a family. -/
structure Assumed (AI : AF F PT NT PHT) : Prop where
  domain : ∃ v, AI.FamilyInst.DOMAIN = ok v
  max_leaves : ∃ v, AI.FamilyInst.MAX_LEAVES = ok v
  peaks_split : ∀ leaves index,
    merkle.formal.environment.model.family.AssumedFamily.peaks_split.default AI leaves index = ok true
  children_split : ∀ position height,
    merkle.formal.environment.model.family.AssumedFamily.children_split.default AI position height =
      ok true
  peaks_tile : ∀ leaves,
    merkle.formal.environment.model.family.AssumedFamily.peaks_tile.default AI leaves = ok true
  children_halve : ∀ start height,
    merkle.formal.environment.model.family.AssumedFamily.children_halve.default AI start height = ok true
  nodes_differ : ∀ a ha b hb,
    merkle.formal.environment.model.family.AssumedFamily.nodes_differ.default AI a ha b hb = ok true

/-- The node at `p` of height `h` is a leaf, or `splits` accepts it. -/
def IsNode (AI : AF F PT NT PHT) (p : merkle.position.Position F) (h : Nat) : Prop :=
  h ≠ 0 → ∀ height : Std.U32, height.val = h → AI.splits p height = ok true

theorem IsNode.splits {AI : AF F PT NT PHT} {p : merkle.position.Position F} {h : Std.U32}
    (n : IsNode AI p h.val) (h0 : h.val ≠ 0) : AI.splits p h = ok true := n h0 h rfl

/-- The next `n` items of the iterator `it` of peaks are nodes. -/
def Iter (AI : AF F PT NT PHT) (n : Nat) (it : PT) : Prop :=
  ∀ index : Std.Usize, index.val < n → ∃ o,
    merkle.formal.environment.model.family.nth_loop
      AI.FamilyInst.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst it index = ok o ∧
    ∀ p h, o = some (p, h) → IsNode AI p h.val

variable {AI : AF F PT NT PHT}

theorem u32_eq {a b : Std.U32} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem isNode_of_splits {p : merkle.position.Position F} {h : Std.U32}
    (e : h = 0#u32 ∨ AI.splits p h = ok true) : IsNode AI p h.val := by
  intro h0 height hh
  rcases e with rfl | e
  · simp at h0
  · rw [u32_eq hh]; exact e

/-- A computation that returns passes through every step. -/
theorem bind_ok_inv {α : Type u} {β : Type v} {x : Result α} {f : α → Result β} {b : β}
    (h : Std.bind x f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp_all

theorem spec_exists {α : Type _} {m : Result α} {Q : α → Prop} (h : m ⦃ x => Q x ⦄) :
    ∃ x, m = ok x ∧ Q x := by
  cases m <;> simp_all

/-- One step of the iterator of peaks. -/
theorem Iter.next {n : Nat} {it : PT} (hn : n + 1 ≤ 4096) (i : Iter AI (n + 1) it) :
    ∃ o it', (NX AI) it = ok (o, it') ∧ (∀ p h, o = some (p, h) → IsNode AI p h.val) ∧
      (o ≠ none → Iter AI n it') := by
  obtain ⟨o0, e0, h0⟩ := i 0#usize (by simp)
  unfold merkle.formal.environment.model.family.nth_loop at e0
  have hz : ¬ (0#usize > 0#usize) := by simp
  simp only [hz, ite_false] at e0
  obtain ⟨⟨o, it'⟩, en, e0⟩ := bind_ok_inv e0
  simp at e0
  subst e0
  refine ⟨o, it', en, h0, fun hne index hi => ?_⟩
  obtain ⟨j, ej, hj⟩ := spec_exists
    (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  obtain ⟨o2, e2, h2⟩ := i j (by scalar_tac)
  refine ⟨o2, ?_, h2⟩
  unfold merkle.formal.environment.model.family.nth_loop at e2
  have hp : j > 0#usize := by scalar_tac
  obtain ⟨k, ek, hk⟩ := spec_exists
    (Std.Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
  have hkj : k = index := UScalar.eq_of_val_eq (by scalar_tac)
  subst hkj
  simp only [hp, ite_true, en, Std.bind_ok] at e2
  cases o with
  | none => exact absurd rfl hne
  | some a => simpa [ek] using e2

theorem Iter.mono {n m : Nat} {it : PT} (i : Iter AI n it) (h : m ≤ n) : Iter AI m it :=
  fun index hi => i index (by omega)

/-- A valid leaf count has a size, and its peaks are nodes. -/
theorem Assumed.size (asm : Assumed AI) (l mx : merkle.location.Location F)
    (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hl : l.1.val ≤ mx.1.val) :
    ∃ p it, AI.FamilyInst.location_to_position l = ok p ∧ AI.FamilyInst.peaks p = ok it ∧
      Iter AI 4096 it := by
  have key : ∀ index, ∃ p it, AI.FamilyInst.location_to_position l = ok p ∧
      AI.FamilyInst.peaks p = ok it ∧ ∃ o, merkle.formal.environment.model.family.nth_loop
        AI.FamilyInst.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst it index = ok o ∧
        ∀ p h, o = some (p, h) → IsNode AI p h.val := by
    intro index
    have e := asm.peaks_split l index
    unfold merkle.formal.environment.model.family.AssumedFamily.peaks_split.default at e
    obtain ⟨li, lph⟩ := l
    obtain ⟨mi, mph⟩ := mx
    have hn : ¬ li > mi := by scalar_tac
    have d : ∀ x, merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x =
      ok x.1 := fun _ => rfl
    rw [d] at e
    simp only [Std.bind_ok, hm, d, if_neg hn] at e
    obtain ⟨p, hp, e⟩ := bind_ok_inv e
    obtain ⟨it, hi, e⟩ := bind_ok_inv e
    obtain ⟨o, ho, e⟩ := bind_ok_inv e
    refine ⟨p, it, hp, hi, o, ho, ?_⟩
    rintro q h rfl
    apply isNode_of_splits
    by_cases h0 : h = 0#u32
    · exact Or.inl h0
    · exact Or.inr (by simpa [h0] using e)
  obtain ⟨p, it, hp, hi, -⟩ := key 0#usize
  refine ⟨p, it, hp, hi, fun index _ => ?_⟩
  obtain ⟨p', it', hp', hi', r⟩ := key index
  obtain rfl : p = p' := by rw [hp] at hp'; simpa using hp'
  obtain rfl : it = it' := by rw [hi] at hi'; simpa using hi'
  exact r

/-- The children of a node of height `n + 1` are nodes of height `n`. -/
theorem Assumed.children (asm : Assumed AI) (p : merkle.position.Position F) (h : Std.U32) (n : Nat)
    (hh : h.val = n + 1) (node : IsNode AI p (n + 1)) :
    ∃ l r, AI.FamilyInst.children p h = ok (l, r) ∧ IsNode AI l n ∧ IsNode AI r n := by
  have hs : AI.splits p h = ok true := node (by omega) h hh
  have e := asm.children_split p h
  unfold merkle.formal.environment.model.family.AssumedFamily.children_split.default at e
  have h0 : ¬ h = 0#u32 := by scalar_tac
  simp only [h0, ite_false, hs, Std.bind_ok] at e
  obtain ⟨⟨l, r⟩, hc, e⟩ := bind_ok_inv e
  refine ⟨l, r, hc, ?_⟩
  by_cases h1 : h = 1#u32
  · have : n = 0 := by scalar_tac
    subst this
    exact ⟨fun c => absurd rfl c, fun c => absurd rfl c⟩
  · obtain ⟨k, ek, hk⟩ := spec_exists
      (Std.U32.sub_spec (x := h) (y := 1#u32) (by scalar_tac))
    simp only [h1, ite_false, ek, Std.bind_ok] at e
    obtain ⟨b, hb, e⟩ := bind_ok_inv e
    have hkn : k.val = n := by scalar_tac
    cases b with
    | false => simp at e
    | true =>
      simp only [ite_true] at e
      exact ⟨hkn ▸ isNode_of_splits (Or.inr hb), hkn ▸ isNode_of_splits (Or.inr e)⟩

/-- `splits` returns on every position of a positive height. -/
theorem Assumed.splits_returns (asm : Assumed AI) (p : merkle.position.Position F) (h : Std.U32)
    (h0 : ¬ h = 0#u32) : ∃ b, AI.splits p h = ok b := by
  have e := asm.children_split p h
  unfold merkle.formal.environment.model.family.AssumedFamily.children_split.default at e
  simp only [h0, ite_false] at e
  obtain ⟨b, hb, -⟩ := bind_ok_inv e
  exact ⟨b, hb⟩


/-! ## The leaves of the nodes -/

theorem one_shl (h : Std.U32) (hh : h.val < 64) :
    ∃ w : Std.U64, (1#u64 <<< h : Result Std.U64) = ok w ∧ w.val = 2 ^ h.val := by
  obtain ⟨w, ew, hw, -⟩ := spec_exists (Std.U64.ShiftLeft_spec 1#u64 h hh)
  refine ⟨w, ew, ?_⟩
  have : 2 ^ h.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hh
  rw [hw, Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)).trans (by simp)

/-- The node at `p` has `2 ^ h` leaves, the first at location `s`. -/
def At (AI : AF F PT NT PHT) (s h : Nat) (p : Std.U64) : Prop :=
  ∃ (start : Std.U64) (height : Std.U32) (q : merkle.position.Position F), start.val = s ∧
    height.val = h ∧ q.1 = p ∧ AI.node (start, ()) height = ok (some q)

/-- Two nodes at one position have the same leaves. -/
theorem Assumed.at_inj (asm : Assumed AI) {s h t g : Nat} {p : Std.U64} (a : At AI s h p)
    (b : At AI t g p) : s = t ∧ h = g := by
  obtain ⟨s, h, q, rfl, rfl, hq, ea⟩ := a
  obtain ⟨t, g, q', rfl, rfl, hq', eb⟩ := b
  have e := asm.nodes_differ (s, ()) h (t, ()) g
  unfold merkle.formal.environment.model.family.AssumedFamily.nodes_differ.default at e
  have d : ∀ x, merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  have d' : ∀ x, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  simp only [ea, eb, Std.bind_ok, d, d', hq, hq', bne_self_eq_false, Bool.false_eq_true, ite_false] at e
  by_cases h1 : s = t
  · rw [if_pos h1] at e
    have h2 : h = g := by simpa using e
    exact ⟨by rw [h1], by rw [h2]⟩
  · rw [if_neg h1] at e; simp at e

/-- The children of a node are the nodes of the halves of its leaves. -/
theorem Assumed.at_children (asm : Assumed AI) {s n : Nat} {p : Std.U64} (hn : n + 1 < 64)
    (a : At AI s (n + 1) p) : ∃ (h : Std.U32) (l r : merkle.position.Position F), h.val = n + 1 ∧
      AI.FamilyInst.children (p, ()) h = ok (l, r) ∧ At AI s n l.1 ∧ At AI (s + 2 ^ n) n r.1 := by
  obtain ⟨s, h, ⟨q, ⟨⟩⟩, rfl, hh, rfl, ea⟩ := a
  have e := asm.children_halve (s, ()) h
  unfold merkle.formal.environment.model.family.AssumedFamily.children_halve.default at e
  have d : ∀ x, merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  have d' : ∀ x, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  have h0 : ¬ h = 0#u32 := by scalar_tac
  simp only [h0, ite_false, ea, Std.bind_ok, d, d'] at e
  obtain ⟨⟨l, r⟩, hc, e⟩ := bind_ok_inv e
  obtain ⟨i, ei, hi⟩ := spec_exists (Std.U32.sub_spec (x := h) (y := 1#u32) (by scalar_tac))
  have hin : i.val = n := by scalar_tac
  obtain ⟨w, ew, hw'⟩ := one_shl i (by omega)
  rw [hin] at hw'
  simp only [uncurry, ei, ew, Std.bind_ok] at e
  obtain ⟨x, ex, e⟩ := bind_ok_inv e
  have hx : x.val = s.val + 2 ^ n := by
    have := Std.UScalar.add_equiv s w
    rw [ex] at this
    have := this.2.1
    omega
  simp only [merkle.location.Location.new, Std.bind_ok] at e
  obtain ⟨o1, e1, e⟩ := bind_ok_inv e
  obtain ⟨o2, e2, e⟩ := bind_ok_inv e
  cases o1 with
  | none => simp at e
  | some u =>
    cases o2 with
    | none => simp at e
    | some v =>
      try simp only [Std.bind_ok] at e
      by_cases h1 : u.1 = l.1
      · rw [if_pos h1] at e
        have h2 : v.1 = r.1 := of_decide_eq_true (by simpa using e)
        exact ⟨h, l, r, hh, hc, ⟨s, i, u, rfl, hin, h1, e1⟩, ⟨x, i, v, hx, hin, h2, e2⟩⟩
      · rw [if_neg h1] at e; simp at e

/-- The iterator of the peaks of `leaves` leaves passes `tiles`. -/
theorem Assumed.tiles (asm : Assumed AI) (l mx : merkle.location.Location F)
    (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hl : l.1.val ≤ mx.1.val) {size : merkle.position.Position F}
    {it : PT} (hs : AI.FamilyInst.location_to_position l = ok size) (hi : AI.FamilyInst.peaks size = ok it) :
    merkle.formal.environment.model.family.tiles_loop
      AI.FamilyInst.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst
      (merkle.formal.environment.model.family.AssumedFamily.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionU32OptionU64
        AI) it () l.1 0#u64 merkle.MAX_PINNED_NODES = ok true := by
  have e := asm.peaks_tile l
  unfold merkle.formal.environment.model.family.AssumedFamily.peaks_tile.default at e
  have d : ∀ x, merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  have hn : ¬ l.1 > mx.1 := by scalar_tac
  simp only [hm, d, Std.bind_ok, if_neg hn, hs, hi] at e
  exact e

/-- What `peaks_tile` checks of one peak. -/
theorem tile_step {start next : Std.U64} {p : merkle.position.Position F} {h : Std.U32}
    (e : (merkle.formal.environment.model.family.AssumedFamily.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionU32OptionU64
        AI).call () (start, (p, h)) = ok (some next)) :
    h.val < 64 ∧ At AI start.val h.val p.1 ∧ next.val = start.val + 2 ^ h.val ∧
      ∃ w, (1#u64 <<< h : Result Std.U64) = ok w ∧ U64.checked_add start w = some next := by
  simp only [merkle.formal.environment.model.family.AssumedFamily.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionU32OptionU64.call] at e
  have d : ∀ x, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst x = ok x.1 :=
    fun _ => rfl
  change (if h ≥ core.num.U64.BITS then ok none else _) = _ at e
  by_cases hb : h ≥ core.num.U64.BITS
  · rw [if_pos hb] at e; simp at e
  rw [if_neg hb] at e
  have hh : h.val < 64 := by simp [core.num.U64.BITS] at hb; omega
  simp only [merkle.location.Location.new, Std.bind_ok] at e
  obtain ⟨o, eo, e⟩ := bind_ok_inv e
  cases o with
  | none => simp at e
  | some q =>
    simp only [d, Std.bind_ok] at e
    by_cases h1 : q.1 = p.1
    · rw [if_pos h1] at e
      obtain ⟨w, ew, e⟩ := bind_ok_inv e
      obtain ⟨w', ew', hw'⟩ := one_shl h hh
      obtain rfl : w = w' := by rw [ew] at ew'; simpa using ew'
      have e : U64.checked_add start w = some next := by simpa using e
      refine ⟨hh, ⟨start, h, q, rfl, rfl, h1, eo⟩, ?_, w, ew, e⟩
      have := U64.checked_add_bv_spec start w
      rw [e] at this
      have := this.2.1
      omega
    · rw [if_neg h1] at e; simp at e


/-! ## The nodes of the claims -/

local notation "NIF" =>
  merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.children

variable {H D : Type _} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The peaks `ps` are nodes. -/
def Nodes (AI : AF F PT NT PHT) (ps : List merkle.formal.environment.proof.element.Peak) : Prop :=
  ∀ pk ∈ ps, IsNode AI (pk.position, ()) pk.height.val

/-- `FamilyNodes::children` of a node are the family's. -/
theorem nodes_children_eq (nodes : merkle.formal.environment.proof.FamilyNodes F H) (p : Std.U64)
    (h : Std.U32) (h0 : h.val ≠ 0) (node : IsNode AI (p, ()) h.val)
    {l r : merkle.position.Position F} (hc : AI.FamilyInst.children (p, ()) h = ok (l, r)) :
    NIF AI HI nodes p h = ok (l.1, r.1) := by
  have hz : ¬ h = 0#u32 := by scalar_tac
  have hs := node.splits h0
  unfold merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.children
  simp only [merkle.position.Position.new, Std.bind_ok, if_neg hz]
  rw [hs]
  simp only [Std.bind_ok, if_true]
  rw [hc]
  obtain ⟨l, _⟩ := l
  obtain ⟨r, _⟩ := r
  simp [merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref]

/-- `FamilyNodes::children` returns on every position and height. -/
theorem Assumed.nodes_children_returns (asm : Assumed AI)
    (nodes : merkle.formal.environment.proof.FamilyNodes F H) (p : Std.U64) (h : Std.U32) :
    ∃ c, NIF AI HI nodes p h = ok c := by
  by_cases hz : h = 0#u32
  · refine ⟨(p, p), ?_⟩
    unfold merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.children
    simp only [merkle.position.Position.new, Std.bind_ok, if_pos hz]
  · obtain ⟨b, hb⟩ := asm.splits_returns (p, ()) h hz
    cases b with
    | false =>
      refine ⟨(p, p), ?_⟩
      unfold merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.children
      simp only [merkle.position.Position.new, Std.bind_ok, if_neg hz]
      rw [hb]
      simp
    | true =>
      have hv : h.val = (h.val - 1) + 1 := by
        have : h.val ≠ 0 := fun c => hz (UScalar.eq_of_val_eq (by simpa using c))
        omega
      have node : IsNode AI (p, ()) h.val := isNode_of_splits (Or.inr hb)
      obtain ⟨l, r, hc, -, -⟩ := asm.children (p, ()) h (h.val - 1) hv (hv ▸ node)
      exact ⟨_, nodes_children_eq nodes p h (by omega) node hc⟩

end commonware_storage.merkle.formal.assumed
