module

public import CommonwareStorage.Gen.Funs

/-! # What the claims assume of a family

`claim%` grants for a family only the assumptions of `AssumedFamily`
(`storage/src/merkle/formal/environment/model/family.rs`): its constants, that a valid leaf count has a
size whose peaks are nodes (`peaks_split`), and that the children of a node are nodes
(`children_split`). Here a node is a position and a height that `splits` accepts, or a leaf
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
