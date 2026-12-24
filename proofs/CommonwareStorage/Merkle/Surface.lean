module

public import CommonwareStorage.Merkle.RangeClaim
public import CommonwareStorage.Merkle.MultiRebuild
public import CommonwareStorage.Merkle.HashRoot
public import CommonwareStorage.Merkle.RangeBridge
public import CommonwareStorage.Merkle.MultiBridge

/-! # The public surface the claims call

Specs of the model's `FamilyNodes` and `multi_inputs`, of production's `multi_proof_positions`,
`Proof::verify_range_inclusion` and `Proof::verify_multi_inclusion`
(`storage/src/merkle/proof.rs`), which the claims `verify_range_binding` and
`verify_multi_binding` of `storage/src/merkle/formal/claims.rs` call, for implementations of
`Family` and `Hasher` whose functions return (`Returns`). `FamilyNodes::peaks` returns on every
leaf count, since it stops after `MAX_PINNED_NODES` peaks whatever the family's iterator does; at a
leaf count where it lists peaks, the run of the iterator it accepts (`Trace`) bounds the walk of
`multi_proof_positions`, which pushes at most `63 * n + 64` positions for `n` locations.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.surface
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes
local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position alloc.vec.into_iter.IntoIter

variable {F H D E PT NT PHT : Type _}

/-- The functions of the implementations `AI.FamilyInst` of `Family` and `HI` of `Hasher` that the
public verifiers call return: hypotheses that `claim%` grants. -/
structure Returns (AI : assumed.AF F PT NT PHT) (HI : merkle.hasher.Hasher H F D PT NT PHT) :
    Prop where
  family : assumed.Assumed AI
  root_bagging : ∀ h, ∃ v, HI.root_bagging h = ok v
  hash : ∀ h parts, ∃ v, HI.hash h parts = ok v
  node_digest : ∀ h p a b, ∃ v, HI.node_digest h p a b = ok v
  leaf_digest : ∀ h p e, ∃ v, HI.leaf_digest h p e = ok v
  fold : ∀ h a b, ∃ v, HI.fold h a b = ok v
  eq : ∀ a b, ∃ v, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok v
  as_ref : ∀ d, ∃ s, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref d = ok s
  deref : ∀ d, ∃ s, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s

/-- The functions of `Family` and cryptographic `Hasher` that the Merkle claims with `Standard<H>`
call return: hypotheses that `claim%` grants. -/
structure CryptoReturns (AI : assumed.AF F PT NT PHT)
    (CHI : commonware_cryptography.Hasher H D) : Prop where
  family : assumed.Assumed AI
  hash : ∀ parts, ∃ d, CHI.hash parts = ok d
  eq : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok v
  as_ref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref d = ok s
  deref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s
  empty : ∃ v, CHI.DigestInst.EMPTY = ok v

/-- Convert `surface.CryptoReturns` to `hash_root.CryptoReturns`. -/
theorem CryptoReturns.toHashRoot {F H D PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : CryptoReturns AI CHI) : hash_root.CryptoReturns AI CHI where
  family := ret.family
  hash := ret.hash
  eq := ret.eq
  as_ref := ret.as_ref
  deref := ret.deref

/-- `Standard<H>`'s `merkle::hasher::Hasher` implementation returns whenever `AI.FamilyInst` and `CHI` do. -/
theorem standard_returns {F H D PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : CryptoReturns AI CHI) :
    Returns AI (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) where
  family := ret.family
  root_bagging h := ⟨h.bagging, by
    simp [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher,
      merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.root_bagging,
      merkle.hasher.Standard.root_bagging]⟩
  hash h parts := by
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
    exact ret.hash parts
  node_digest h p a b := by
    obtain ⟨p, _⟩ := p
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    simp only [hsa, hsb, Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  leaf_digest h p e := by
    obtain ⟨p, _⟩ := p
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    simp only [Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  fold h a b := by
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    simp only [hsa, hsb, Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  eq := ret.eq
  as_ref := ret.as_ref
  deref := ret.deref

/-- Convert `surface.CryptoReturns` to `range_bridge.Returns`. -/
theorem CryptoReturns.toRangeBridge {F H D PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : CryptoReturns AI CHI) :
    range_bridge.Returns AI (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) where
  family := ret.family
  root_bagging := (standard_returns ret).root_bagging
  empty := ret.empty

variable {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-! ## Plumbing -/

theorem location_as_u64_eq (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 AI.FamilyInst l = ok l.1 := by
  obtain ⟨i, u⟩ := l; rfl

@[step] theorem location_as_u64.spec (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 AI.FamilyInst l ⦃ x => x = l.1 ⦄ := by
  rw [location_as_u64_eq]; simp

theorem nodes_new_eq (HI : merkle.hasher.Hasher H F D PT NT PHT) (hasher : H) :
    merkle.formal.environment.proof.FamilyNodes.new AI.FamilyInst HI hasher = ok { hasher, family := () } := rfl

@[step] theorem nodes_new.spec (HI : merkle.hasher.Hasher H F D PT NT PHT) (hasher : H) :
    merkle.formal.environment.proof.FamilyNodes.new AI.FamilyInst HI hasher ⦃ x => x = { hasher, family := () } ⦄ := by
  rw [nodes_new_eq]; simp

@[step] theorem position_deref.spec (p : merkle.position.Position F) :
    merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst p ⦃ x => x = p.1 ⦄ := by
  obtain ⟨i, u⟩ := p; simp [merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref]

@[step] theorem location_deref.spec (l : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst l ⦃ x => x = l.1 ⦄ := by
  obtain ⟨i, u⟩ := l; simp [merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref]

theorem location_new_eq (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v = @ok (merkle.location.Location F) (v, ()) := rfl

@[step] theorem location_new.spec (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v ⦃ x => x.1 = v ⦄ :=
  (Std.WP.spec_ok (p := fun x : merkle.location.Location F => x.1 = v) (v, ())).mpr rfl

theorem location_gt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.gt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (b.1.val < a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_gt_iff_gt

theorem location_gt_pair (a b : Std.U64) (u w : core.marker.PhantomData F) :
    core.cmp.PartialOrd.gt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) (a, u) (b, w) =
      ok (decide (b.val < a.val)) := location_gt_eq _ _

theorem location_lt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.lt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (a.1.val < b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

/-! ## The peaks of `FamilyNodes` -/

/-- The loop of `FamilyNodes::peaks` returns on every iterator whose `next` returns: it stops
once `MAX_PINNED_NODES` peaks are listed. -/
theorem peaks_loop.spec :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 → assumed.Iter AI (m + 1) it →
      FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start peaks
        ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none => simp
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none => simp
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      have iter' := iter' (by simp)
      simp [hlt]
      split
      · simp
      · step*
        have := congrArg List.length peaks1_post
        simp only [List.length_append, List.length_singleton] at this
        simp only [alloc.vec.Vec.length] at *
        omega

/-- A run of the iterator of peaks `it` of `AI.FamilyInst` that `FamilyNodes::peaks` accepts, after `k`
peaks whose leaves end at `s`: at most `MAX_PINNED_NODES` peaks, each of height below 64, whose
leaves end at most at `u64::MAX`. -/
inductive Trace (AI : assumed.AF F PT NT PHT) : PT → Nat → Nat → Prop
  | done {it it' : PT} {k s : Nat} : (NX AI.FamilyInst) it = ok (none, it') → Trace AI it k s
  | step {it it' : PT} {k s : Nat} {p : merkle.position.Position F} {h : Std.U32} :
      (NX AI.FamilyInst) it = ok (some (p, h), it') → assumed.IsNode AI p h.val → k < 64 → h.val < 64 → s + 2 ^ h.val ≤ Std.U64.max →
      Trace AI it' (k + 1) (s + 2 ^ h.val) → Trace AI it k s

/-- A list of peaks that the loop of `FamilyNodes::peaks` returns comes from a run that it
accepts. -/
theorem peaks_loop.spec_trace :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 → assumed.Iter AI (m + 1) it →
      FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start peaks
        ⦃ o => o.isSome → Trace AI it peaks.length start.val ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none => simpa using Trace.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none => simpa using Trace.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      have iter' := iter' (by simp)
      simp [hlt]
      split
      · simp
      · step*
        · have := congrArg List.length peaks1_post
          simp only [List.length_append, List.length_singleton] at this
          simp only [alloc.vec.Vec.length] at *
          omega
        · have hl := congrArg List.length peaks1_post
          simp only [List.length_append, List.length_singleton] at hl
          have tr := o_post ‹_›
          simp only [alloc.vec.Vec.length] at tr hm
          rw [hl] at tr
          cases o1 with
          | none => simp_all
          | some z =>
            simp only at o1_post cf_post
            have hz : z = val := by
              have h2 := cf_post.symm.trans ‹cf = core.ops.control_flow.ControlFlow.Continue val›
              simpa using h2
            subst hz
            rw [o1_post.2.1, i2_post] at tr
            exact Trace.step ho (node _ _ rfl) (by omega) (by omega) (by rw [← i2_post]; exact o1_post.1) tr

section Returns

variable (ret : Returns AI HI)
include ret

@[step] theorem max_leaves.spec :
    AI.FamilyInst.MAX_LEAVES ⦃ v => AI.FamilyInst.MAX_LEAVES = ok v ⦄ := by
  obtain ⟨v, hv⟩ := ret.family.max_leaves; rw [hv]; simp

omit ret in
@[step] theorem family_peaks.spec (p : merkle.position.Position F)
    (hp : ∃ it, AI.FamilyInst.peaks p = ok it) :
    AI.FamilyInst.peaks p ⦃ v => AI.FamilyInst.peaks p = ok v ⦄ := by
  obtain ⟨v, hv⟩ := hp; rw [hv]; simp

/-- `Position::try_from` of a location: its position, whose peaks are nodes, if the location is
valid. -/
@[step] theorem position_try_from.spec (l : merkle.location.Location F) :
    merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst l ⦃ r =>
      match r with
      | .Ok p => AI.FamilyInst.location_to_position l = ok p ∧
          ∃ it, AI.FamilyInst.peaks p = ok it ∧ assumed.Iter AI 4096 it
      | .Err _ => True ⦄ := by
  obtain ⟨m, hm⟩ := ret.family.max_leaves
  unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid
  obtain ⟨i, u⟩ := l
  simp only [hm, location_as_u64_eq, Std.bind_ok]
  by_cases h : i.val ≤ m.1.val
  · obtain ⟨p, it, hp, hit, iter⟩ := ret.family.size (i, u) _ hm h
    simp [h, hp, hit, iter]
  · simp [h]

/-- `FamilyNodes::peaks` returns on every leaf count. -/
theorem nodes_peaks_returns (nodes : merkle.formal.environment.proof.FamilyNodes F H) (leaves : Std.U64) :
    FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes leaves
      ⦃ _ => True ⦄ := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks
  obtain ⟨r, hr, post⟩ := spec_exists (position_try_from.spec ret (leaves, ()))
  rw [location_new_eq, Std.bind_ok, hr]
  cases r with
  | Err e => simp
  | Ok size =>
  obtain ⟨-, it, hit, iter⟩ := post
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit]
  exact peaks_loop.spec 64 it 0#u64 _ (by simp) (iter.mono (by omega))

/-- `FamilyNodes::peaks` returns on every leaf count, what it returns. -/
@[step] theorem nodes_peaks.spec (nodes : merkle.formal.environment.proof.FamilyNodes F H) (leaves : Std.U64) :
    FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes leaves
      ⦃ o => FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes leaves =
        ok o ⦄ := by
  obtain ⟨o, ho, -⟩ := spec_exists (nodes_peaks_returns ret nodes leaves)
  rw [ho]; simp

/-- The digests of `FamilyNodes` over a family and a hasher whose functions return are lawful. -/
theorem lawful (hasher : H) :
    Lawful (NI AI HI)
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
      ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H) where
  children_ok p h := ret.family.nodes_children_returns (HI := HI) { hasher, family := () } p h
  leaf_ok p e := by
    obtain ⟨v, hv⟩ := ret.leaf_digest hasher (p, ()) e
    exact ⟨v, by
      simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.leaf_digest,
        merkle.position.Position.new, merkle.position.Position, Std.bind_ok, hv]⟩
  node_ok p a b := by
    obtain ⟨v, hv⟩ := ret.node_digest hasher (p, ()) a b
    exact ⟨v, by
      simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.node_digest,
        merkle.position.Position.new, merkle.position.Position, Std.bind_ok, hv]⟩
  fold_ok a b := by
    obtain ⟨v, hv⟩ := ret.fold hasher a b
    exact ⟨v, by
      simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.fold, hv]⟩
  commit_ok n i f := by
    obtain ⟨dom, hdom⟩ := ret.family.domain
    obtain ⟨bg, hbg⟩ := ret.root_bagging hasher
    obtain ⟨sf, hsf⟩ := ret.deref f
    change ∃ d, merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.commit AI HI { hasher, family := () } n i f = ok d
    unfold merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.commit
    simp only [hdom, hbg, hsf, Std.bind_ok, lift]
    cases bg <;> simp only [merkle.Bagging.domain, Std.bind_ok] <;>
      by_cases hi : i = 0#usize <;> simp only [hi, ↓reduceIte, Std.bind_ok] <;>
      simpa [Std.bind_ok] using ret.hash hasher _
  backward_ok := by
    obtain ⟨v, hv⟩ := ret.root_bagging hasher
    simp [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.backward,
      hv, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq]
  peaks_ok n := (spec_exists (nodes_peaks_returns ret { hasher, family := () } n)).imp
    fun _ h => h.1
  as_ref_ok := ret.as_ref

end Returns

/-! ## `verify_range_inclusion` -/

/-- On a nonempty range with valid peaks, `verify_range_inclusion` under `Standard<H>` returns,
and accepts only if `range_root` over `FamilyNodes` returns a root that `eq` matches with `root`. -/
theorem verify_range_inclusion.spec {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : CryptoReturns AI CHI) {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (proof : merkle.proof.Proof F D)
    (hasher : merkle.hasher.Standard H)
    (start : merkle.location.Location F) (elements : Slice E) (root : D)
    (ne : elements.length ≠ 0)
    (hpeaks : range_bridge.PeaksValid AI
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) hasher proof.leaves.1) :
    merkle.proof.Proof.verify_range_inclusion AI.FamilyInst CHI.DigestInst
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI)
      (Shared0T.Insts.CoreConvertAsRef AE)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter E)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT E)
      proof hasher start elements root ⦃ b => b = true → ∃ r,
        merkle.formal.environment.proof.range.range_root
          (NI AI (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI))
          (merkle.formal.environment.proof.LeafBytes.Blanket AE)
          { hasher, family := () } proof.leaves.1
          proof.inactive_peaks start.1 (UScalar.cast .U64 elements.len) elements
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          root r = ok true ⦄ := by
  let SI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI
  have law := lawful (standard_returns ret) hasher
  have hroot : ∀ (leaves : merkle.location.Location F) (toFold committed : Std.Usize)
      (peaks : Slice D), peaks.val ≠ [] →
      SI.root_with_folded_peaks
        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter D)
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT D)
        hasher leaves toFold committed peaks =
        ok ((foldPeaksN law peaks.val toFold.val).map (commitF law leaves.1 committed)) := by
    intro leaves toFold committed peaks hne
    have hs := hash_root.standard_root_with_folded_peaks.spec ret.toHashRoot hasher leaves toFold
      committed peaks hne
    obtain ⟨o, ho, hop⟩ := spec_exists hs
    rw [ho, hop]
  obtain ⟨b, hb, hiff⟩ := range_bridge.verify_range_inclusion_slice law ret.toRangeBridge hroot ae
    proof ret.eq start elements root ne hpeaks
  rw [hb, Std.WP.spec_ok]
  exact hiff.mp

/-! ## `multi_proof_positions` -/

section Positions

variable (ret : Returns AI HI)
include ret

omit ret in
@[step] theorem location_add.spec (l : merkle.location.Location F) (x : Std.U64)
    (h : l.1.val + x.val ≤ Std.U64.max) :
    merkle.location.Location.Insts.CoreOpsArithAddU64Location.add AI.FamilyInst l x
      ⦃ r => r.1.val = l.1.val + x.val ⦄ := by
  obtain ⟨i, u⟩ := l
  unfold merkle.location.Location.Insts.CoreOpsArithAddU64Location.add
  step*

omit ret in
/-- The closures of `multi_proof_positions` and `collect_multi_siblings` compare locations. -/
@[step] theorem location_lt_call (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.lt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b ⦃ _ => True ⦄ := by
  rw [location_lt_eq]; simp

/-- `Subtree::children` of a subtree of height `h + 1` whose leaves end by `u64::MAX`: two
subtrees of height `h` that split its leaves. -/
@[step] theorem subtree_children.spec (t : merkle.proof.Subtree F) (h : Nat)
    (node : assumed.IsNode AI t.pos (h + 1)) (hh : t.height.val = h + 1) (h64 : h + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (h + 1) ≤ Std.U64.max) :
    merkle.proof.Subtree.children AI.FamilyInst t ⦃ l r =>
      l.height.val = h ∧ r.height.val = h ∧ l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ h ∧
      assumed.IsNode AI l.pos h ∧ assumed.IsNode AI r.pos h ⦄ := by
  obtain ⟨lp, rp, hc, nl, nr⟩ := ret.family.children t.pos t.height h hh node
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  step*

/-- The identity location extractor closure passed by `multi_proof_positions`. -/
abbrev locIdFn (AI : assumed.AF F PT NT PHT) :=
  merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation AI.FamilyInst

/-- `collect_multi_siblings_by` returns and pushes at most `height` positions per location, on a
subtree of height below 64 whose leaves end by `u64::MAX`. -/
@[step] theorem collect_multi_siblings.spec :
    ∀ (h : Nat) (t : merkle.proof.Subtree F) (locs : Slice (merkle.location.Location F))
      (out : alloc.vec.Vec (merkle.position.Position F)),
      assumed.IsNode AI t.pos h → t.height.val = h → h < 64 →
      t.leaf_start.1.val + 2 ^ h ≤ Std.U64.max →
      out.length + h * locs.length ≤ Std.Usize.max →
      merkle.proof.Subtree.collect_multi_siblings_by AI.FamilyInst (locIdFn AI) t locs () out
        ⦃ out' => out'.length ≤ out.length + h * locs.length ⦄ := by
  intro h
  induction h with
  | zero =>
    intro t locs out _ hh _ _ _
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : t.height = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hh
    simp [this]
  | succ h ih =>
    intro t locs out node hh h64 hs hout
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : ¬ t.height = 0#u32 := fun e => by rw [e] at hh; simp at hh
    simp only [this, ite_false]
    step with subtree_children.spec ret t h node hh h64 hs
    step with core.slice.Slice.partition_point.spec_le_length
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        AI.FamilyInst (locIdFn AI)) locs ((), right.leaf_start) (by
      intro ⟨_, p⟩ x _
      simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
        merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
        locIdFn,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
        Std.bind_ok, location_lt_eq]
      simp)
    step*
    have hn : locs.length = left_items.length + right_items.length := by omega
    have e1 : (h + 1) * locs.length = h * left_items.length + h * right_items.length +
        left_items.length + right_items.length := by rw [hn]; ring
    have hl2 : left.leaf_start.1.val + 2 ^ h ≤ Std.U64.max := by
      rw [left_post]
      have := Nat.pow_succ 2 h
      omega
    have hr2 : right.leaf_start.1.val + 2 ^ h ≤ Std.U64.max := by
      rw [left_post1]
      have := Nat.pow_succ 2 h
      omega
    simp only [alloc.vec.Vec.length] at *
    have hb := b_post
    simp only [eq_iff_iff] at hb
    split
    · have hl0 : left_items.length = 0 := hb.mp ‹_›
      step*
      have hb1 := b1_post
      simp only [eq_iff_iff] at hb1
      split
      · simp
      · have hr0 : right_items.length ≠ 0 := fun e => ‹¬b1 = true› (hb1.mpr e)
        simp only [hl0, Nat.mul_zero] at e1
        step*
        · rw [x_post]; simp only [List.length_append, List.length_singleton]; omega
        · rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega
    · have hl0 : left_items.length ≠ 0 := fun e => ‹¬b = true› (hb.mpr e)
      step*
      have hb1 := b1_post
      simp only [eq_iff_iff] at hb1
      split
      · have hr0 : right_items.length = 0 := hb1.mp ‹_›
        simp only [hr0, Nat.mul_zero] at e1
        step*
        rw [out'_post]; simp only [List.length_append, List.length_singleton]; omega
      · have hr0 : right_items.length ≠ 0 := fun e => ‹¬b1 = true› (hb1.mpr e)
        step*
        · rw [x_post]; simp only [List.length_append, List.length_singleton]; omega
        · rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega
        · rw [out'_post, List.length_append, List.length_singleton]
          rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega

omit ret in
@[step] theorem subtree_leaf_end.spec (t : merkle.proof.Subtree F) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.leaf_end AI.FamilyInst t ⦃ r => r.1.val = t.leaf_start.1.val + 2 ^ t.height.val ⦄ := by
  unfold merkle.proof.Subtree.leaf_end
  step*

/-- The walk over the peaks of `multi_proof_positions` returns on a run of the iterator of peaks
that `FamilyNodes::peaks` accepts, when `63 * n + 64` positions fit in memory. -/
theorem multi_proof_positions_loop.spec {it : PT} {k s : Nat} (tr : Trace AI it k s) :
    ∀ (locations : Slice (merkle.location.Location F))
      (positions : alloc.vec.Vec (merkle.position.Position F))
      (remaining : Slice (merkle.location.Location F)) (leaf_start : merkle.location.Location F),
      leaf_start.1.val = s → remaining.length ≤ locations.length → k ≤ 64 →
      positions.length + 63 * remaining.length + (64 - k) ≤ 63 * locations.length + 64 →
      63 * locations.length + 64 ≤ Std.Usize.max →
      merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it locations () positions remaining leaf_start
        ⦃ _ => True ⦄ := by
  induction tr with
  | done ho =>
    intro locations positions remaining leaf_start _ _ _ _ _
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp [ho]
  | @step it it' k s p h ho node hk hh hb tr ih =>
    intro locations positions remaining leaf_start hls hrem hk64 hinv hmax
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp only [ho, Std.bind_ok]
    step with subtree_leaf_end.spec { pos := p, height := h, leaf_start } hh (by simp only; omega) as ⟨ls1, hls1⟩
    step with core.slice.Slice.partition_point.spec_le_length
      (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        AI.FamilyInst (locIdFn AI)) remaining ((), ls1) (by
      intro ⟨_, p⟩ x _
      simp only [merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
        merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
        locIdFn,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
        Std.bind_ok, location_lt_eq]
      simp)
    step*
    have hls1' : ls1.1.val = s + 2 ^ h.val := by rw [hls1, hls]
    have hsel : 63 * selected.length + 63 * rest.length = 63 * remaining.length := by omega
    have hmul : h.val * selected.length ≤ 63 * selected.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hb' := b_post
    simp only [eq_iff_iff] at hb'
    simp only [alloc.vec.Vec.length] at *
    split
    · have h0 : selected.length = 0 := hb'.mp ‹_›
      step*
      rw [positions2_post]
      simp only [List.length_append, List.length_singleton]
      omega
    · have h0 : selected.length ≠ 0 := fun e => ‹¬b = true› (hb'.mpr e)
      step with collect_multi_siblings.spec ret h.val { pos := p, height := h, leaf_start } selected
        positions node rfl hh (by simp only; omega) (by simp only [alloc.vec.Vec.length]; omega)
      step*
      rw [positions2_post]
      simp only [List.length_append, List.length_singleton, alloc.vec.Vec.length] at *
      omega

omit ret in
theorem position_lt_eq (a b : merkle.position.Position F) :
    (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst).partialOrdInst.lt a b =
      ok (decide (a.1.val < b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    merkle.position.Position.Insts.CoreCmpOrd,
    merkle.position.Position.Insts.CoreCmpPartialOrdPosition,
    merkle.position.Position.Insts.CoreCmpPartialOrdPosition.partial_cmp,
    merkle.position.Position.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

/-- The bounds check of `multi_proof_positions_by` returns. -/
@[step] theorem check_bounds.spec
    (c : merkle.proof.multi_proof_positions_by.closure F (merkle.location.Location F)
      (merkle.proof.multi_proof_positions.closure F PT NT PHT) PT NT PHT)
    (l : merkle.location.Location F) :
    merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
      AI.FamilyInst (locIdFn AI) c l ⦃ _ => True ⦄ := by
  obtain ⟨mx, hm⟩ := ret.family.max_leaves
  unfold merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
    merkle.location.Location.checked_add
  obtain ⟨i, u⟩ := l
  simp only [hm, location_as_u64_eq, Std.bind_ok, lift]
  cases hc : i.checked_add 1#u64 with
  | none =>
    simp [hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    by_cases hv : v.val ≤ mx.1.val
    · simp [hc, hv, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        merkle.location.Location.new, location_gt_eq]
      split <;> simp
    · simp [hc, hv, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

omit ret in
@[step] theorem location_eq.spec (a b : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq AI.FamilyInst a b ⦃ _ => True ⦄ := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq]

/-- The end of `multi_proof_positions`: the walk over the peaks, then the sort. -/
theorem positions_tail.spec (locations : Slice (merkle.location.Location F))
    (leaf_start : merkle.location.Location F) (hls : leaf_start.1 = 0#u64) (it : PT)
    (tr : Trace AI it 0 0) (hmax : 63 * locations.length + 64 ≤ Std.Usize.max) :
    (do
      let positions ← merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it locations ()
        (alloc.vec.Vec.new (merkle.position.Position F)) locations leaf_start
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut positions)
      let s1 ← core.slice.Slice.sort_unstable (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst) s
      ok (core.result.Result.Ok (E := merkle.Error F) (deref_mut_back s1))) ⦃ _ => True ⦄ := by
  step with multi_proof_positions_loop.spec ret tr locations
    (alloc.vec.Vec.new (merkle.position.Position F)) locations leaf_start
    (by rw [hls]; rfl) le_rfl (by omega) (by simp [alloc.vec.Vec.length]) hmax
  simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
  step with core.slice.Slice.sort_unstable.spec _ (fun x : merkle.position.Position F => x.1.val)
    _ (fun a _ b _ => position_lt_eq a b)

/-- The check of the locations of `multi_proof_positions` returns. -/
theorem multi_proof_positions_loop0.spec (leaves : merkle.location.Location F)
    (locations : Slice (merkle.location.Location F)) (size : merkle.position.Position F)
    (hp : ∃ it, AI.FamilyInst.peaks size = ok it)
    (tr : ∀ it, AI.FamilyInst.peaks size = ok it → Trace AI it 0 0)
    (hmax : 63 * locations.length + 64 ≤ Std.Usize.max) :
    ∀ (n : Nat) (iter : core.slice.iter.Iter (merkle.location.Location F))
      (previous : merkle.location.Location F), iter.slice.length - iter.i = n →
      merkle.proof.multi_proof_positions_by_loop0 AI.FamilyInst (locIdFn AI) iter leaves locations () size previous
        ⦃ _ => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro iter previous hn
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hn; omega
    rw [merkle.proof.multi_proof_positions_by_loop0]
    step as ⟨o, iter1, ho, _, _⟩
    rw [ho, hnone]
    step*
    exact positions_tail.spec ret locations leaf_start leaf_start_post iter2 (tr _ iter2_post) hmax
  | succ n ih =>
    intro iter previous hn
    rw [merkle.proof.multi_proof_positions_by_loop0]
    simp only [locIdFn,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call]
    step*
    all_goals first
      | exact positions_tail.spec ret locations leaf_start leaf_start_post iter2 (tr _ iter2_post)
          hmax
      | (have hlt : iter.i < iter.slice.length := by
           by_contra hc
           have : (iter.slice.val)[iter.i]? = none := by
             rw [List.getElem?_eq_none]; simp only [Slice.length] at hc ⊢; omega
           simp_all
         rw [o_post1, o_post2]; simp only [hlt, ↓reduceIte]; omega)

/-- A leaf count at which `FamilyNodes::peaks` lists peaks gives a run of the iterator of peaks
that it accepts. -/
theorem peaks_some_trace (nodes : merkle.formal.environment.proof.FamilyNodes F H) (v : Std.U64)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes v =
      ok (some l))
    (size : merkle.position.Position F)
    (hs : AI.FamilyInst.location_to_position (v, ()) = ok size)
    (it : PT) (hit : AI.FamilyInst.peaks size = ok it) : Trace AI it 0 0 := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks at hp
  obtain ⟨r, hr, hrp⟩ := spec_exists (position_try_from.spec ret (v, ()))
  rw [location_new_eq, Std.bind_ok, hr] at hp
  cases r with
  | Err e => simp at hp
  | Ok s' =>
  simp only at hrp
  obtain ⟨hrp, it1, hit1, iter⟩ := hrp
  rw [hs] at hrp
  simp only [Std.Result.ok.injEq] at hrp
  subst hrp
  obtain rfl : it = it1 := by rw [hit] at hit1; simpa using hit1
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit] at hp
  have h := peaks_loop.spec_trace 64 it 0#u64 (alloc.vec.Vec.new _) (by simp)
    (iter.mono (by omega))
  rw [hp, Std.WP.spec_ok] at h
  simpa using h rfl

/-- `multi_proof_positions` returns at a leaf count at which `FamilyNodes::peaks` lists peaks,
when `63 * n + 64` positions fit in memory. -/
@[step] theorem multi_proof_positions.spec (nodes : merkle.formal.environment.proof.FamilyNodes F H)
    (leaves : merkle.location.Location F) (locations : Slice (merkle.location.Location F))
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes leaves.1 =
      ok (some l))
    (hn : locations.length < Std.Usize.max / 64) :
    merkle.proof.multi_proof_positions AI.FamilyInst leaves locations ⦃ _ => True ⦄ := by
  have hmax : 63 * locations.length + 64 ≤ Std.Usize.max := by omega
  obtain ⟨v, u⟩ := leaves
  unfold merkle.proof.multi_proof_positions merkle.proof.multi_proof_positions_by
  step*
  obtain ⟨first, rest⟩ := p
  simp only [locIdFn,
    merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
    merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
    Std.bind_ok]
  step*
  obtain ⟨hval, it, hit, -⟩ : AI.FamilyInst.location_to_position (v, u) = ok val ∧
      ∃ it, AI.FamilyInst.peaks val = ok it ∧ assumed.Iter AI 4096 it := by
    have h2 := cf1_post
    rw [‹cf1 = core.ops.control_flow.ControlFlow.Continue val›] at h2
    cases r1 with
    | Ok p =>
      simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at h2
      rw [h2]; exact r1_post
    | Err e => simp at h2
  exact multi_proof_positions_loop0.spec ret (v, u) locations val ⟨it, hit⟩
    (fun it hit => peaks_some_trace ret nodes v l hp val hval it hit) hmax _ iter first rfl

/-- `multi_inputs` returns at a leaf count at which `FamilyNodes::peaks` lists peaks,
when `63 * n + 64` positions fit in memory. -/
@[step] theorem multi_inputs.spec {DI : commonware_cryptography.Digest D}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E))
    (nodes : merkle.formal.environment.proof.FamilyNodes F H) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes
      proof.leaves.1 = ok (some l))
    (hn : els.length < Std.Usize.max / 64) :
    merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els ⦃ o => ∀ L X Q, o = some (L, X, Q) →
      L.val = els.val.map (fun x => x.1.1) ∧ X.val = els.val.map (fun x => elemF (leafBytes_blanket ae) x.2) ⦄ := by
  unfold merkle.formal.environment.proof.multi_inputs
  step as ⟨i, hi, hi0⟩
  step as ⟨m, hm⟩
  step as ⟨locations, hlen, hlocs⟩
  have hlv : locations.val = els.val.map Prod.fst := by
    rw [hlocs Prod.fst (by
      intro ⟨a, e⟩ _
      simp [merkle.formal.environment.proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationELocation.call_mut]),
      hm, hi, hi0, List.drop_zero]
  have hdl : locations.deref.length = els.length := by
    simp [Slice.length, deref_val, hlv]
  step with multi_proof_positions.spec ret nodes proof.leaves locations.deref l hp (by rw [hdl]; exact hn)
  split
  · rename_i _ ps
    split
    · simp
    · obtain ⟨loc1, hloc1_eq, hloc1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter locations).map
        (fInst := P.Insts.CoreOpsFunctionFnMutTupleLocationU64 AI.FamilyInst)
        (merkle.location.Location.as_u64 AI.FamilyInst) (fun x => x.1) (by
          intro ⟨a, u⟩ _
          simp [P.Insts.CoreOpsFunctionFnMutTupleLocationU64.call_mut,
            merkle.location.Location.as_u64])).collect (by
        rw [List.length_map]; exact locations.property))
      have hlv1 : loc1.val = els.val.map (fun x => x.1.1) := by
        rw [hloc1, hlv, List.map_map]; rfl
      obtain ⟨pos1, hpos1_eq, hpos1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter ps).map
        (fInst := P.Insts.CoreOpsFunctionFnMutTuplePositionU64 AI.FamilyInst)
        (merkle.position.Position.as_u64 AI.FamilyInst) (fun x => x.1) (by
          intro ⟨b, u⟩ _
          simp [P.Insts.CoreOpsFunctionFnMutTuplePositionU64.call_mut,
            merkle.position.Position.as_u64])).collect (by
        rw [List.length_map]; exact ps.property))
      simp only [alloc.vec.IntoIteratorVec.into_iter,
        core.iter.traits.iterator.Iterator.map.default]
      dsimp only [alloc.vec.into_iter.IntoIter]
      simp only [Std.bind_ok, hloc1_eq, hpos1_eq]
      obtain ⟨sel, hsel_eq, hsel⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.sliceIter i).map
        (fInst := merkle.formal.environment.proof.multi_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8 AI.FamilyInst DI AE)
        () (fun x => elemF (leafBytes_blanket ae) x.2) (by
          intro ⟨a, e⟩ _
          have he : AE.as_ref e = ok (elemF (leafBytes_blanket ae) e) := by
            rw [elemF_blanket]; exact Classical.choose_spec (ae e)
          simp [merkle.formal.environment.proof.multi_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8.call_mut,
            he])).collect (by
        rw [List.length_map, hi, hi0, List.drop_zero]; exact els.property))
      have hsv : sel.val = els.val.map (fun x => elemF (leafBytes_blanket ae) x.2) := by
        rw [hsel, hi, hi0, List.drop_zero]
      simp only [hsel_eq, Std.bind_ok, Std.WP.spec_ok, Option.some.injEq, Prod.mk.injEq]
      rintro L X Q ⟨rfl, rfl, rfl⟩
      exact ⟨hlv1, hsv⟩
  · simp

end Positions

/-! ## `verify_multi_inclusion` -/

/-- On nonempty elements, at a leaf count at which `FamilyNodes::peaks` lists valid tiling peaks
and when `63 * n + 64` positions fit in memory and `multi_inputs` positions strictly ascend,
`verify_multi_inclusion` under `Standard<H>` returns, and accepts only if `multi_inputs` returns
inputs on which `multi_root` over `FamilyNodes` returns a root that `eq` matches with `root`. -/
theorem verify_multi_inclusion.spec {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : CryptoReturns AI CHI)
    (ne_ok : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne a b = ok v)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (hasher : merkle.hasher.Standard H)
    (els : Slice (merkle.location.Location F × E)) (root : D) (ne : els.length ≠ 0)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI)
      { hasher, family := () } proof.leaves.1 = ok (some l))
    (hn : els.length < Std.Usize.max / 64)
    (valid : ValidFrom l.val 0 proof.leaves.1.val)
    (distinct : ∀ L X Q,
      merkle.formal.environment.proof.multi_inputs AI.FamilyInst CHI.DigestInst AE proof els = ok (some (L, X, Q)) →
      AscFrom Q.val 0) :
    merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst CHI.DigestInst
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) AE proof
      hasher els root ⦃ b => b = true → ∃ L X Q r,
        merkle.formal.environment.proof.multi_inputs AI.FamilyInst CHI.DigestInst AE proof els =
          ok (some (L, X, Q)) ∧
        merkle.formal.environment.proof.multi.multi_root
          (NI AI (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI))
          (merkle.formal.environment.proof.LeafBytes.Blanket
            (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
          CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
          { hasher, family := () } proof.leaves.1 proof.inactive_peaks
          { locations := L.deref, elements := X.deref, positions := Q.deref,
            digests := proof.digests.deref } = ok (some r) ∧
        CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          r root = ok true ⦄ := by
  let SI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI
  have law := lawful (standard_returns ret) hasher
  have hroot : multi_bridge.RootSpec law proof.leaves proof.inactive_peaks := by
    intro peaks hne
    exact hash_root.standard_root.spec ret.toHashRoot hasher proof.leaves proof.inactive_peaks peaks hne
  obtain ⟨b, hb, himp⟩ := multi_bridge.verify_multi_inclusion_leaves_safety law ret.family ret.eq ne_ok
    ret.empty ae proof els root hroot ne l hp hn valid distinct
  rw [hb, Std.WP.spec_ok]
  exact himp

end commonware_storage.merkle.formal.surface
