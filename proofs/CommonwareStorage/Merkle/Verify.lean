module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.MultiExtract
public import CommonwareStorage.Merkle.MultiReject
public import CommonwareStorage.Merkle.MultiComplete

/-! # `verify_range_binding` and `verify_multi_binding` return `true`

Proves `verify_range_binding` and `verify_multi_binding` of
`storage/src/merkle/formal/claims.rs`: once production's public verifiers accept both proofs, the
roots they rebuilt are those of `range_root` and `multi_root` (`Surface.lean`), on the inputs the
claims pass them (for multi-proofs, the inputs `multi_inputs` returns, which the claim
computes with the same call), and `extract_range` and `extract_multi` find the collision.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof
open claims.terms environment.model environment.extract

variable {F H D E PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The indices that `merkle_preconditions` returns are those of `input.location` in both ranges,
which hold it and give different elements there. -/
@[step] theorem merkle_preconditions.spec {DI : commonware_cryptography.Digest D}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (input : claims.inputs.VerifyRangeBinding F D E) :
    merkle_preconditions AI.FamilyInst DI AE input ⦃ o => ∀ i j, o = some (i, j) →
      ∃ (ina : input.a.start.1.val ≤ input.location.val ∧
          input.location.val - input.a.start.1.val < (alloc.vec.Vec.deref input.a.elements).length)
        (inb : input.b.start.1.val ≤ input.location.val ∧
          input.location.val - input.b.start.1.val < (alloc.vec.Vec.deref input.b.elements).length),
        i.val = input.location.val - input.a.start.1.val ∧
        j.val = input.location.val - input.b.start.1.val ∧
        elemF (leafBytes_blanket ae) ((alloc.vec.Vec.deref input.a.elements).val[input.location.val -
            input.a.start.1.val]'ina.2) ≠
          elemF (leafBytes_blanket ae) ((alloc.vec.Vec.deref input.b.elements).val[input.location.val -
            input.b.start.1.val]'inb.2) ⦄ := by
  have hca : (UScalar.cast .U64 input.a.elements.len).val = input.a.elements.length := by
    simp [alloc.vec.Vec.len]
  have hcb : (UScalar.cast .U64 input.b.elements.len).val = input.b.elements.length := by
    simp [alloc.vec.Vec.len]
  have cast_a : ∀ x : Std.U64, x.val < input.a.elements.length →
      (UScalar.cast .Usize x).val = x.val := fun x h =>
    cast_usize_val (alloc.vec.Vec.deref input.a.elements) x (by simpa [alloc.vec.Vec.deref])
  have cast_b : ∀ x : Std.U64, x.val < input.b.elements.length →
      (UScalar.cast .Usize x).val = x.val := fun x h =>
    cast_usize_val (alloc.vec.Vec.deref input.b.elements) x (by simpa [alloc.vec.Vec.deref])
  have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
    rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
  unfold merkle_preconditions
  step*
  have hi := cast_a i4 (by scalar_tac)
  have hj := cast_b i7 (by scalar_tac)
  intro i j' h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨by scalar_tac, by simp [alloc.vec.Vec.deref]; scalar_tac⟩,
    ⟨by scalar_tac, by simp [alloc.vec.Vec.deref]; scalar_tac⟩, by scalar_tac, by scalar_tac,
    fun h => ‹¬b = true› (b_post.mpr ?_)⟩
  subst t_post t1_post s_post s1_post
  simp only [alloc.vec.Vec.deref] at h
  simpa [i10_post, j_post, hi, hj, i4_post, i7_post, sa_post, sb_post] using h

/-- `Standard<H>`'s `root_with_folded_peaks` folds and commits as `range_root` does. -/
theorem hash_root_eq {F H D PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : surface.CryptoReturns AI CHI) (hasher : merkle.hasher.Standard H)
    (law : Lawful (FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes AI
        (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI))
      CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
      ({ hasher, family := () } : FamilyNodes F (merkle.hasher.Standard H)))
    (leaves : merkle.location.Location F) (toFold committed : Std.Usize)
    (peaks : Slice D) (hne : peaks.val ≠ []) :
    (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI).root_with_folded_peaks
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter D)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT D)
      hasher leaves toFold committed peaks =
      ok ((foldPeaksN law peaks.val toFold.val).map (commitF law leaves.1 committed)) := by
  obtain ⟨o, ho, hop⟩ := spec_exists (hash_root.standard_root_with_folded_peaks.spec ret.toHashRoot
    hasher leaves toFold committed peaks hne)
  rw [ho, hop]

/-- `surface.verify_range_inclusion.spec` for elements of any universe, as the claim quantifies over
them: on a nonempty range with valid peaks, `verify_range_inclusion` under `Standard<H>` returns,
and accepts only if `range_root` over `FamilyNodes` returns a root. -/
theorem verify_range_accepts {F H D PT NT PHT : Type} {E : Type _}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : surface.CryptoReturns AI CHI) {AE : core.convert.AsRef E (Slice Std.U8)}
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
          (FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes AI
            (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI))
          (merkle.formal.environment.proof.LeafBytes.Blanket AE)
          { hasher, family := () } proof.leaves.1
          proof.inactive_peaks start.1 (UScalar.cast .U64 elements.len) elements
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ⦄ := by
  have law := surface.lawful (surface.standard_returns ret) hasher
  obtain ⟨b, hb, hiff⟩ := range_bridge.verify_range_inclusion_slice law ret.toRangeBridge
    (hash_root_eq ret hasher law) ae proof ret.eq start elements root ne hpeaks
  rw [hb, Std.WP.spec_ok]
  intro h
  obtain ⟨r, hr, -⟩ := hiff.mp h
  exact ⟨r, hr⟩

set_option maxHeartbeats 4000000 in
theorem verify_range_binding_true {F H D PT NT PHT : Type} {E : Type _}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.CryptoReturns AI CHI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (hasher : merkle.hasher.Standard H)
    (input : claims.inputs.VerifyRangeBinding F D E) :
    claims.verify_range_binding AI CHI AE hasher input ⦃ r => r = true ⦄ := by
  have sret := surface.standard_returns ret
  have law := surface.lawful sret hasher
  obtain ⟨root, location, ⟨proofA, startA, eaV⟩, ⟨proofB, startB, ebV⟩⟩ := input
  obtain ⟨xa, hxa, hxap⟩ := spec_exists (range_root_listed law (leafBytes_blanket ae) proofA.leaves.1
    proofA.inactive_peaks startA.1 (UScalar.cast .U64 (alloc.vec.Vec.deref eaV).len)
    (alloc.vec.Vec.deref eaV) proofA.digests.deref)
  obtain ⟨xb, hxb, hxbp⟩ := spec_exists (range_root_listed law (leafBytes_blanket ae) proofB.leaves.1
    proofB.inactive_peaks startB.1 (UScalar.cast .U64 (alloc.vec.Vec.deref ebV).len)
    (alloc.vec.Vec.deref ebV) proofB.digests.deref)
  obtain ⟨ra, ua⟩ := xa
  obtain ⟨rb, ub⟩ := xb
  obtain ⟨rfl, hla⟩ := hxap
  obtain ⟨rfl, hlb⟩ := hxbp
  unfold claims.verify_range_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  step with merkle_preconditions.spec ae
  rcases o with _ | ⟨i, j⟩
  · simp
  obtain ⟨ina, inb, hi, hj, differ⟩ := o_post i j rfl
  generalize alloc.vec.Vec.deref eaV = ea at *
  generalize alloc.vec.Vec.deref ebV = eb at *
  have hca := cast_len_u64 ea
  have hcb := cast_len_u64 eb
  have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
    rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
  simp only []
  step as ⟨t, t_post⟩
  step as ⟨a, a_post⟩
  step as ⟨t1, t1_post⟩
  step as ⟨b, b_post⟩
  step with verify_range_accepts ret ae proofA hasher startA ea root
    (by scalar_tac) (surface.family_peaks_valid ret.family hasher _) as ⟨ba, ba_post⟩
  split
  swap
  · simp
  step with verify_range_accepts ret ae proofB hasher startB eb root
    (by scalar_tac) (surface.family_peaks_valid ret.family hasher _) as ⟨bb, bb_post⟩
  split
  swap
  · simp
  obtain ⟨ra', hra'⟩ := ba_post ‹_›
  obtain ⟨rb', hrb'⟩ := bb_post ‹_›
  rw [hxa] at hra' ⊢
  simp only [Std.bind_ok, uncurry]
  rw [hxb] at hrb' ⊢
  simp only [Std.bind_ok, uncurry]
  simp only [ok.injEq, Prod.mk.injEq, and_true] at hra' hrb'
  subst hra' hrb'
  obtain ⟨La, ua, fa, hla', hfa, rfl⟩ := hla ra' rfl
  obtain ⟨Lb, ub, fb, hlb', hfb, rfl⟩ := hlb rb' rfl
  simp only []
  step as ⟨b3, b3_post⟩
  split
  swap
  · simp
  have ea_eq : a = elemF (leafBytes_blanket ae) (ea.val[location.val - startA.1.val]'ina.2) := by
    rw [a_post, t_post]; congr 1; simp [hi]
  have eb_eq : b = elemF (leafBytes_blanket ae) (eb.val[location.val - startB.1.val]'inb.2) := by
    rw [b_post, t1_post]; congr 1; simp [hj]
  rw [ea_eq, eb_eq]
  step with extract_range.spec law (leafBytes_blanket ae) location proofA.leaves.1 proofB.leaves.1 startA.1
    startB.1 proofA.inactive_peaks proofB.inactive_peaks ea eb proofA.digests.deref
    proofB.digests.deref La Lb ua ub fa fb hla' hlb' hfa hfb (b3_post.mp ‹_›) ina inb differ
  rw [← ea_eq, ← eb_eq] at *
  step*

/-- A root that `multi_root` returns is the one its model computes. -/
theorem multi_root_some {N : Type _} {H : element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful H AD nodes)
    {AE : merkle.formal.environment.proof.LeafBytes E}
    (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
    {leaves : Std.U64} {inactive : Std.Usize} {inputs : multi.Multi E D} {r : D}
    (h : multi.multi_root H AE AD nodes leaves inactive inputs = ok (some r)) :
    (multiListN law ae leaves inputs).bind (fun l =>
      (foldPeaksN law l inactive.val).map (commitF law leaves inactive)) = some r := by
  obtain ⟨o, ho, hpost⟩ := spec_exists (multi_root.spec law ae leaves inactive inputs)
  rw [h, ok.injEq] at ho
  rw [ho]
  exact hpost.symm

/-- `slice::binary_search` over positions returns on every slice, sorted or not, and an index it finds
holds the position. -/
theorem position_search_returns {F PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
    (s : Slice (merkle.position.Position F)) (p : merkle.position.Position F) :
    ∃ r, core.slice.Slice.binary_search (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst) s p = ok r ∧
      ∀ i, r = .Ok i → ∃ h : i.val < s.val.length, (s.val[i.val]'h).1 = p.1 := by
  have call : ∀ x : merkle.position.Position F,
      (core.slice.Slice.binary_search.closure (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst)).call_mut p x =
        ok (compare x.1.val p.1.val, p) := by
    rintro ⟨x, _⟩
    obtain ⟨p, _⟩ := p
    simp [core.slice.Slice.binary_search.closure, merkle.position.Position.Insts.CoreCmpOrd,
      merkle.position.Position.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
  -- The loop keeps the comparator's state.
  have loop : ∀ size base, 1 ≤ size → base + size ≤ s.length →
      ∃ b, core.slice.Slice.binary_search_by_loop
        (core.slice.Slice.binary_search.closure (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst)) s p base size =
          ok (b, p) ∧ b < s.length := by
    intro size
    induction size using Nat.strong_induction_on with
    | _ size ih =>
      intro base h1 h2
      rw [core.slice.Slice.binary_search_by_loop]
      by_cases h : 1 < size
      · have hm : base + size / 2 < s.length := by omega
        simp only [h, ite_true, hm, ↓reduceDIte, call, Std.bind_ok, bind_tc_ok]
        split
        · exact ih _ (by omega) _ (by omega) (by omega)
        · exact ih _ (by omega) _ (by omega) (by omega)
      · simp only [h, ite_false]
        exact ⟨base, rfl, by omega⟩
  unfold core.slice.Slice.binary_search core.slice.Slice.binary_search_by
  split
  · exact ⟨_, rfl, fun i h => by simp at h⟩
  · rename_i h0
    obtain ⟨b, hb, hlt⟩ := loop s.length 0 (by omega) (by omega)
    simp only [hb, Std.bind_ok, bind_tc_ok, hlt, ↓reduceDIte, call]
    split
    · rename_i he
      refine ⟨_, rfl, fun i h => ?_⟩
      simp only [core.result.Result.Ok.injEq] at h
      subst h
      exact ⟨hlt, UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp he)⟩
    · split
      · exact ⟨_, rfl, fun i h => by simp at h⟩
      · exact ⟨_, rfl, fun i h => by simp at h⟩

set_option maxHeartbeats 4000000 in
/-- `verify_multi_inclusion` returns, whether or not the positions `multi_proof_positions` gives are
distinct, which `surface.verify_multi_inclusion.spec` asks for: the claim calls it on one proof
when the other has no `multi_inputs`. The closure that looks up the digest at a position is
one of a proof with distinct positions. -/
theorem verify_multi_returns {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : surface.CryptoReturns AI CHI)
    (ne_ok : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne a b = ok v)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (hasher : merkle.hasher.Standard H)
    (els : Slice (merkle.location.Location F × E)) (root : D) (ne : els.length ≠ 0)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI)
      { hasher, family := () } proof.leaves.1 = ok (some l))
    (hn : els.length < Std.Usize.max / 64)
    (valid : ValidFrom l.val 0 proof.leaves.1.val) :
    ∃ b, merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst CHI.DigestInst
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) AE proof
      hasher els root = ok b := by
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI
  have law := surface.lawful (surface.standard_returns ret) hasher
  have hroot : multi_bridge.RootSpec law proof.leaves proof.inactive_peaks := fun peaks hne =>
    hash_root.standard_root.spec ret.toHashRoot hasher proof.leaves proof.inactive_peaks peaks hne
  obtain ⟨locs, hlocs⟩ : ∃ locs : Slice (merkle.location.Location F),
      locs.val = els.val.map Prod.fst :=
    ⟨Slice.from (els.val.map Prod.fst) (by rw [List.length_map]; exact els.property),
      by rw [Slice.from_val]⟩
  have hll : locs.length = els.length := by simp [Slice.length, hlocs]
  obtain ⟨r, hr, hrp⟩ := spec_exists (multi_bridge.multi_proof_positions.spec law ret.family
    { hasher, family := () } proof.leaves locs l hp (by rw [hll]; exact hn))
  have hby := multi_bridge.multi_proof_positions_by_eq (AI := AI) (LB := merkle.proof.LeafBytes.Blanket AE)
    CHI.DigestInst HI proof.leaves els locs hlocs
  rw [hr] at hby
  have hne : ¬ els.val = [] := fun h => ne (by rw [Slice.length, h]; rfl)
  unfold merkle.proof.Proof.verify_multi_inclusion merkle.proof.Proof.verify_multi_inclusion_leaves
  cases r with
  | Err e => exact ⟨false, by simp [core.slice.Slice.is_empty, hne, HI, hby]⟩
  | Ok ps =>
    by_cases hlen : ps.val.length = proof.digests.val.length
    swap
    · exact ⟨false, by simp [core.slice.Slice.is_empty, hne, HI, hby, hlen]⟩
    obtain ⟨-, hasc, hlt⟩ := hrp ⟨ps, rfl⟩
    obtain ⟨mx, size, it, hm, hs, hit, h64, hrun⟩ := multi_bridge.nodes_peaks_run ret.family hp
    obtain ⟨ed, hed⟩ := ret.empty
    have hs' : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst proof.leaves =
      ok (.Ok size) := hs
    -- The digest the verifier looks up at each position.
    have look : ∀ p, ∃ o, (multi_bridge.witnessFn AI HI (merkle.proof.LeafBytes.Blanket AE)).call
        (ps, { leaves := proof.leaves, inactive_peaks := proof.inactive_peaks, digests := proof.digests }) p =
          ok o ∧ (o.isSome → p.1 ∈ ps.val.map (fun x => x.1)) := by
      intro p
      obtain ⟨r, hr1, hr2⟩ := position_search_returns (AI := AI) ps.deref p
      change ∃ o, merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
        AI.FamilyInst CHI.DigestInst HI (merkle.proof.LeafBytes.Blanket AE) (ps, proof) p = ok o ∧
          (o.isSome → p.1 ∈ ps.val.map (fun x => x.1))
      unfold merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
      cases r with
      | Err i => exact ⟨none, by simp [hr1], by simp⟩
      | Ok i =>
        obtain ⟨hi, he⟩ := hr2 i rfl
        rw [deref_val] at hi
        simp only [deref_val] at he
        have hx : proof.digests.index (core.slice.index.SliceIndexUsizeSlice D) i =
            ok (proof.digests.val[i.val]'(by omega)) := by
          rw [alloc.vec.Vec.index_slice_index]
          obtain ⟨x, hx, hxv⟩ := spec_exists (alloc.vec.Vec.index_usize_spec proof.digests i
            (by simp only [alloc.vec.Vec.length]; omega))
          rw [hx, hxv]
        exact ⟨some (proof.digests.val[i.val]'(by omega)), by simp [hr1, hx,
          merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeD.call_once],
          fun _ => by rw [← he]; exact List.mem_map_of_mem (List.getElem_mem hi)⟩
    choose w hw hmem using look
    -- The positions with a digest, once each, in order.
    let S : List Std.U64 := ((ps.val.map (fun x => x.1)).dedup.filter (fun q => (w (q, ())).isSome)).mergeSort
      (fun a b => decide (a.val ≤ b.val))
    have hperm : S.Perm ((ps.val.map (fun x => x.1)).dedup.filter (fun q => (w (q, ())).isSome)) :=
      List.mergeSort_perm _ _
    have hSmem : ∀ q, q ∈ S ↔ (w (q, ())).isSome := by
      intro q
      rw [hperm.mem_iff, List.mem_filter, List.mem_dedup]
      exact ⟨fun h => h.2, fun h => ⟨hmem (q, ()) h, h⟩⟩
    have hSlen : S.length ≤ Std.Usize.max := by
      rw [hperm.length_eq]
      refine (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans ?_)
      rw [List.length_map]; exact ps.property
    have hSsort : Sorted S := by
      have h1 : S.Pairwise (fun a b => a.val ≤ b.val) := by
        have := List.pairwise_mergeSort (le := fun a b : Std.U64 => decide (a.val ≤ b.val))
          (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
          ((ps.val.map (fun x => x.1)).dedup.filter (fun q => (w (q, ())).isSome))
        exact this.imp (fun h => by simpa using h)
      have h2 : S.Nodup := hperm.nodup_iff.mpr ((List.nodup_dedup _).filter _)
      intro i j hij hj
      have a := List.pairwise_iff_getElem.mp h1 i j (by omega) hj hij
      have b := List.pairwise_iff_getElem.mp h2 i j (by omega) hj hij
      have : (S[i]'(by omega)).val ≠ S[j].val := fun e => b (UScalar.eq_of_val_eq e)
      omega
    let inputs : multi.Multi (Slice Std.U8) D :=
      { locations := Slice.from (els.val.map (fun x => x.1.1)) (by rw [List.length_map]; exact els.property),
        elements := Slice.from (els.val.map (fun x => elemF (leafBytes_blanket ae) x.2))
          (by rw [List.length_map]; exact els.property),
        positions := Slice.from S hSlen,
        digests := Slice.from (S.map (fun q => (w (q, ())).getD ed)) (by rw [List.length_map]; exact hSlen) }
    have hLasc : Sorted inputs.locations.val := by
      apply sorted_of_asc
      intro j hj _
      simp only [inputs, Slice.from_val, List.length_map] at hj
      have h := List.isChain_iff_getElem.mp hasc j (by rw [hlocs, List.length_map]; exact hj)
      simp only [inputs, Slice.from_val, List.getElem_map]
      simpa only [hlocs, List.getElem_map] using h
    have st : multi_bridge.Stands (LB := merkle.proof.LeafBytes.Blanket AE) (leafBytes_blanket multi_bridge.aeS)
        (multi_bridge.witnessFn AI HI (merkle.proof.LeafBytes.Blanket AE))
        (ps, { leaves := proof.leaves, inactive_peaks := proof.inactive_peaks, digests := proof.digests })
        inputs els.val := by
      refine ⟨⟨hLasc, by simpa only [inputs, Slice.from_val] using hSsort,
        by simp [inputs, Slice.length, Slice.from_val]⟩, by simp only [inputs, Slice.from_val], ?_, ?_⟩
      · intro i h h' scratch
        refine ⟨scratch, ?_⟩
        have e1 : inputs.elements.val[i]'h' = elemF (leafBytes_blanket ae) els.val[i].2 := by
          simp only [inputs, Slice.from_val, List.getElem_map]
        have e2 : ∀ s, elemF (leafBytes_blanket multi_bridge.aeS) s = s := by
          intro s
          rw [elemF_blanket multi_bridge.aeS]
          have h1 := Classical.choose_spec (multi_bridge.aeS s)
          have h2 : (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
            ok s := rfl
          exact (multi_bridge.ok_inj (h2.symm.trans h1)).symm
        rw [e1, e2, elemF_blanket ae]
        have h1 : ∀ e, (merkle.proof.LeafBytes.Blanket AE).as_bytes e scratch = ok (Classical.choose (ae e), scratch) :=
          fun e => (congrArg (fun m => Std.bind m (fun s => ok (s, scratch))) (Classical.choose_spec (ae e))).trans
            (by simp)
        exact h1 _
      · rintro ⟨p, ⟨⟩⟩
        refine (hw (p, ())).trans ?_
        congr 1
        have hps : inputs.positions.val = S := by simp only [inputs, Slice.from_val]
        have hds : inputs.digests.val = S.map (fun q => (w (q, ())).getD ed) := by
          simp only [inputs, Slice.from_val]
        unfold witnessN
        simp only [Slice.length, hps, hds, List.length_map]
        cases hf : findN S p.val 0 S.length with
        | none =>
          simp only
          by_contra hc
          have hs : (w (p, ())).isSome := Option.isSome_iff_ne_none.mpr hc
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((hSmem p).mpr hs)
          rw [findN_complete S hSsort p.val 0 S.length i (Nat.zero_le _) hi le_rfl (by rw [he])] at hf
          simp at hf
        | some i =>
          obtain ⟨-, hi, hi', he⟩ := findN_some _ _ _ _ _ hf
          have he : S[i] = p := UScalar.eq_of_val_eq he
          have hs := (hSmem p).mp (he ▸ List.getElem_mem hi')
          simp only [hi', ↓reduceDIte, List.getElem_map, he]
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
          simp [hd]
    have hlt' : ∀ i (h : i < inputs.locations.val.length), inputs.locations.val[i].val < proof.leaves.1.val := by
      intro i h
      simp only [inputs, Slice.from_val, List.length_map] at h
      simp only [inputs, Slice.from_val, List.getElem_map]
      apply hlt
      rw [hlocs]
      exact List.mem_map_of_mem (List.getElem_mem h)
    have hpos0 : 0 < els.val.length := List.length_pos_iff.mpr hne
    have hfull : l.val ≠ [] := by
      intro h
      rw [h] at valid
      have h1 := hlt' 0 (by simpa [inputs, Slice.from_val] using hpos0)
      simp only [ValidFrom] at valid
      omega
    obtain ⟨b, hb, -⟩ := multi_bridge.verify_loop_eq law (leafBytes_blanket multi_bridge.aeS) ret.family
      ret.eq ne_ok
      proof.leaves proof.inactive_peaks proof.digests hroot els root st hlt' l.val hfull h64 l.val.length it
      0#usize 0 0 (Array.repeat 64#usize ed) (alloc.vec.Vec.new Std.U8) els (0#u64, ()) (by simp)
      (by simpa using hrun) (by simpa using valid) rfl (Nat.zero_le _) (by simp) (fun _ _ _ => Nat.zero_le _)
    refine ⟨b, ?_⟩
    simp [core.slice.Slice.is_empty, hne, HI, hby, hlen, hs', hed, multi_bridge.location_new_eq, hit]
    exact (Std.bind_ok _ _).trans hb

/-- `multi_proof_positions` rejects a leaf count that the family does not allow. -/
theorem multi_proof_positions_invalid {F PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
    (leaves : merkle.location.Location F) (locations : Slice (merkle.location.Location F))
    (mx : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hl : ¬ leaves.1.val ≤ mx.1.val) :
    ∃ e, merkle.proof.multi_proof_positions AI.FamilyInst leaves locations = ok (.Err e) := by
  unfold merkle.proof.multi_proof_positions merkle.proof.multi_proof_positions_by
  obtain ⟨o, ho, -, -⟩ := spec_exists (core.slice.Slice.split_first.spec locations)
  rw [ho]
  have hs : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst leaves =
      ok (.Err (merkle.Error.LocationOverflow leaves)) := surface.try_from_err leaves.1 mx hm hl
  cases o with
  | none => simp
  | some p =>
    obtain ⟨first, rest⟩ := p
    simp only [Std.bind_ok, merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call]
    obtain ⟨r, hr, -⟩ := spec_exists (multi_bridge.check_bounds.spec hm leaves first)
    cases r with
    | Err e => simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok u => simp [hr, core.result.Result.Insts.CoreOpsTry.branch, hs,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem multi_inputs_invalid {F D E PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
    {DI : commonware_cryptography.Digest D} {AE : core.convert.AsRef E (Slice Std.U8)}
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E))
    (mx : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok mx)
    (hl : ¬ proof.leaves.1.val ≤ mx.1.val) :
    merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els = ok none := by
  obtain ⟨S, hS⟩ : ∃ locs : Slice (merkle.location.Location F),
      locs.val = els.val.map Prod.fst :=
    ⟨Slice.from (els.val.map Prod.fst) (by rw [List.length_map]; exact els.property),
      by rw [Slice.from_val]⟩
  obtain ⟨e, he⟩ := multi_proof_positions_invalid proof.leaves S mx hm hl
  obtain ⟨o, ho, rfl⟩ := spec_exists (surface.multi_inputs.none (DI := DI) (AE := AE)
    proof els S hS _ he (by simp))
  exact ho

theorem verify_multi_invalid {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : surface.CryptoReturns AI CHI) {AE : core.convert.AsRef E (Slice Std.U8)}
    (proof : merkle.proof.Proof F D) (hasher : merkle.hasher.Standard H)
    (els : Slice (merkle.location.Location F × E)) (root : D) (ne : els.length ≠ 0)
    (mx : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok mx)
    (hl : ¬ proof.leaves.1.val ≤ mx.1.val) :
    merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst CHI.DigestInst
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) AE proof
      hasher els root = ok false := by
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI
  obtain ⟨locs, hlocs⟩ : ∃ locs : Slice (merkle.location.Location F),
      locs.val = els.val.map Prod.fst :=
    ⟨Slice.from (els.val.map Prod.fst) (by rw [List.length_map]; exact els.property),
      by rw [Slice.from_val]⟩
  obtain ⟨e, he⟩ := multi_proof_positions_invalid proof.leaves locs mx hm hl
  have hby := multi_bridge.multi_proof_positions_by_eq (AI := AI) (LB := merkle.proof.LeafBytes.Blanket AE)
    CHI.DigestInst HI proof.leaves els locs hlocs
  rw [he] at hby
  have hne : ¬ els.val = [] := fun h => ne (by rw [Slice.length, h]; rfl)
  unfold merkle.proof.Proof.verify_multi_inclusion merkle.proof.Proof.verify_multi_inclusion_leaves
  simp [core.slice.Slice.is_empty, hne, HI, hby]

/-- The positions that `multi_inputs` gives ascend strictly: they are those of different nodes. -/
theorem multi_inputs_asc {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    (ret : surface.CryptoReturns AI CHI) {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : merkle.hasher.Standard H)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E))
    (hn : els.length < Std.Usize.max / 64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI
      (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI)
      { hasher, family := () } proof.leaves.1 = ok (some l))
    {L X Q} (hin : merkle.formal.environment.proof.multi_inputs AI.FamilyInst CHI.DigestInst AE proof els =
      ok (some (L, X, Q))) : AscFrom Q.val 0 := by
  have sret := surface.standard_returns ret
  have law := surface.lawful sret hasher
  obtain ⟨S, hS⟩ : ∃ locs : Slice (merkle.location.Location F),
      locs.val = els.val.map Prod.fst :=
    ⟨Slice.from (els.val.map Prod.fst) (by rw [List.length_map]; exact els.property),
      by rw [Slice.from_val]⟩
  have hSl : S.length = els.length := by simp [Slice.length, hS]
  obtain ⟨r, hr, hrp⟩ := spec_exists (multi_bridge.multi_proof_positions.spec law ret.family
    { hasher, family := () } proof.leaves S l hp (by rw [hSl]; exact hn))
  have hnone : ¬ ∀ ps, r = .Ok ps → ps.length ≠ proof.digests.length := by
    intro h
    obtain ⟨o, ho, hoo⟩ := spec_exists (surface.multi_inputs.none (DI := CHI.DigestInst) (AE := AE)
      proof els S hS r hr h)
    rw [hin, hoo] at ho; simp at ho
  push_neg at hnone
  obtain ⟨ps, rfl, hlen⟩ := hnone
  obtain ⟨o, ho, L', X', Q', rfl, -, -, hQ⟩ := spec_exists (surface.multi_inputs.some
    (DI := CHI.DigestInst) ae proof els S hS ps hr hlen)
  rw [hin] at ho
  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨-, -, rfl⟩ := ho
  obtain ⟨hne, hasc, hlt⟩ := hrp ⟨ps, rfl⟩
  have hasc' : AscFrom (S.val.map (fun x => x.1)) 0 := by
    intro j hj _
    rw [List.length_map] at hj
    have h := List.isChain_iff_getElem.mp hasc j hj
    simpa only [List.getElem_map] using h
  obtain ⟨hpk, h64, valid, hnd⟩ := surface.family_some law sret (fun _ => Slice.new Std.U8) _ l hp
  obtain ⟨r', hr', hps⟩ := spec_exists (surface.multi_proof_positions.reads sret hasher law (fun _ => Slice.new Std.U8)
    proof.leaves S l hp valid h64 (by rw [hSl]; exact hn)
    (fun h => hne (List.eq_nil_of_length_eq_zero h)) hasc' (fun x hx => hlt x hx))
  obtain ⟨ps', rfl, hperm, hsorted⟩ := hps
  obtain rfl : ps = ps' := by rw [hr] at hr'; simpa using hr'
  rw [hQ]
  refine asc_of_sorted_nodup _ hsorted (hperm.nodup_iff.mpr ?_)
  exact hnd.sublist ((peakReadsN_sublist law _ _ l.val 0).map Prod.fst)

set_option maxHeartbeats 4000000 in
theorem verify_multi_binding_true {F H D E PT NT PHT : Type}
    {AI : assumed.AF F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}
    {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.CryptoReturns AI CHI)
    (ne_ok : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne a b = ok v)
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : merkle.hasher.Standard H)
    (input : claims.inputs.VerifyMultiBinding F D E) :
    claims.verify_multi_binding AI CHI AE hasher input ⦃ r => r = true ⦄ := by
  have sret := surface.standard_returns ret
  have law := surface.lawful sret hasher
  have ae' : ∀ s, ∃ s',
      (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
        ok s' := fun s => ⟨s, rfl⟩
  obtain ⟨root, location, ⟨proofA, eaV⟩, ka, ⟨proofB, ebV⟩, kb⟩ := input
  unfold claims.verify_multi_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  generalize alloc.vec.Vec.deref eaV = ea
  generalize alloc.vec.Vec.deref ebV = eb
  generalize hmA : merkle.formal.environment.proof.multi_inputs AI.FamilyInst CHI.DigestInst AE proofA ea = mA
  generalize hmB : merkle.formal.environment.proof.multi_inputs AI.FamilyInst CHI.DigestInst AE proofB eb = mB
  step*
  obtain ⟨mx, hm⟩ := ret.family.max_leaves
  have hlenA : ea.length ≠ 0 := by scalar_tac
  have hlenB : eb.length ≠ 0 := by scalar_tac
  -- A proof with a leaf count that the family does not allow has no inputs and is rejected.
  by_cases hla : proofA.leaves.1.val ≤ mx.1.val
  swap
  · have hB : ∃ o, mB = ok o := by
      by_cases hlb : proofB.leaves.1.val ≤ mx.1.val
      · obtain ⟨peaks_b, o1_post, -⟩ := surface.family_peaks
          (HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) ret.family
          { hasher, family := () } proofB.leaves.1 mx hm hlb
        obtain ⟨o, ho, -⟩ := spec_exists (surface.multi_inputs.spec sret
          (DI := CHI.DigestInst) ae proofB eb _ peaks_b o1_post (by scalar_tac))
        exact ⟨o, by rw [← hmB, ho]⟩
      · exact ⟨none, by rw [← hmB, multi_inputs_invalid proofB eb mx hm hlb]⟩
    obtain ⟨o, hB⟩ := hB
    rw [← hmA, multi_inputs_invalid proofA ea mx hm hla, hB]
    simp only [Std.bind_ok]
    rw [verify_multi_invalid ret proofA hasher ea root hlenA mx hm hla]
    simp
  obtain ⟨peaks_a, o_post, ha64, hva', -⟩ := surface.family_peaks
    (HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) ret.family
    { hasher, family := () } proofA.leaves.1 mx hm hla
  by_cases hlb : proofB.leaves.1.val ≤ mx.1.val
  swap
  · obtain ⟨oa, hinA, -⟩ := spec_exists (surface.multi_inputs.spec sret
      (DI := CHI.DigestInst) ae proofA ea _ peaks_a o_post (by scalar_tac))
    rw [← hmA, hinA, ← hmB, multi_inputs_invalid proofB eb mx hm hlb]
    obtain ⟨ba, hba⟩ := verify_multi_returns ret ne_ok ae proofA hasher ea root hlenA peaks_a
      o_post (by scalar_tac) hva'
    rcases oa with _ | ⟨LA, XA, QA⟩ <;>
      simp only [Std.bind_ok, hba, verify_multi_invalid ret proofB hasher eb root hlenB mx hm hlb] <;>
      cases ba <;> simp
  obtain ⟨peaks_b, o1_post, hb64, hvb', -⟩ := surface.family_peaks
    (HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher AI.FamilyInst CHI) ret.family
    { hasher, family := () } proofB.leaves.1 mx hm hlb
  obtain ⟨oa, hinA, hvA⟩ := spec_exists (surface.multi_inputs.spec sret
    (DI := CHI.DigestInst) ae proofA ea _ peaks_a o_post (by scalar_tac))
  obtain ⟨ob, hinB, hvB⟩ := spec_exists (surface.multi_inputs.spec sret
    (DI := CHI.DigestInst) ae proofB eb _ peaks_b o1_post (by scalar_tac))
  rw [← hmA, hinA]
  simp only [Std.bind_ok]
  rw [← hmB, hinB]
  simp only [Std.bind_ok]
  clear hmA hmB mA mB
  rcases oa with _ | ⟨LA, XA, QA⟩
  · -- The verifier rejects a proof without inputs.
    step with surface.verify_multi_inclusion.spec ret ne_ok ae proofA hasher ea root (by scalar_tac) peaks_a
      o_post (by scalar_tac) hva' (by intro L X Q h; rw [hinA] at h; simp at h) as ⟨ba, ba_post⟩
    split
    · obtain ⟨L, X, Q, r, h, -⟩ := ba_post ‹_›
      rw [hinA] at h; simp at h
    · simp
  rcases ob with _ | ⟨LB, XB, QB⟩
  · obtain ⟨ba, hba⟩ := verify_multi_returns ret ne_ok ae proofA hasher ea root (by scalar_tac) peaks_a
      o_post (by scalar_tac) hva'
    simp only [hba, Std.bind_ok]
    split
    · step with surface.verify_multi_inclusion.spec ret ne_ok ae proofB hasher eb root (by scalar_tac) peaks_b
        o1_post (by scalar_tac) hvb' (by intro L X Q h; rw [hinB] at h; simp at h) as ⟨bb, bb_post⟩
      cases bb with
      | false => simp
      | true =>
        obtain ⟨L, X, Q, r, h, -⟩ := bb_post rfl
        rw [hinB] at h; simp at h
    · simp
  obtain ⟨hLA, hXA⟩ := hvA LA XA QA rfl
  obtain ⟨hLB, hXB⟩ := hvB LB XB QB rfl
  simp only []
  have hda : AscFrom QA.val 0 := multi_inputs_asc ret ae hasher proofA ea (by scalar_tac) peaks_a o_post hinA
  have hdb : AscFrom QB.val 0 := multi_inputs_asc ret ae hasher proofB eb (by scalar_tac) peaks_b o1_post hinB
  step with surface.verify_multi_inclusion.spec ret ne_ok ae proofA hasher ea root (by scalar_tac) peaks_a
    o_post (by scalar_tac) hva' (by
      intro L X Q h; rw [hinA] at h
      simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; exact hda) as ⟨b2, b2_post⟩
  split
  · step with surface.verify_multi_inclusion.spec ret ne_ok ae proofB hasher eb root (by scalar_tac) peaks_b
      o1_post (by scalar_tac) hvb' (by
        intro L X Q h; rw [hinB] at h
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.2]; exact hdb) as ⟨b3, b3_post⟩
    split
    · obtain ⟨_, _, _, rA, hinA', hrootA, -⟩ := b2_post ‹_›
      obtain ⟨_, _, _, rB, hinB', hrootB, -⟩ := b3_post ‹_›
      rw [hinA] at hinA'
      rw [hinB] at hinB'
      simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hinA' hinB'
      obtain ⟨rfl, rfl, rfl⟩ := hinA'
      obtain ⟨rfl, rfl, rfl⟩ := hinB'
      have hsA := multi_root_some law (leafBytes_blanket ae') hrootA
      have hsB := multi_root_some law (leafBytes_blanket ae') hrootB
      have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
        rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
      have h_as_ref' : ∀ s, (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s ⦃ s' => s' = s ⦄ :=
        fun s => by simp [Shared0T.Insts.CoreConvertAsRef.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref]
      have hae' := leafBytes_blanket ae'
      step*
      rw [‹o2 = some ra›] at o2_post
      rw [‹o3 = some rb›] at o3_post
      obtain ⟨LA', hLA', hra⟩ := Option.bind_eq_some_iff.mp o2_post.symm
      obtain ⟨fa, hfa, rfl⟩ := Option.map_eq_some_iff.mp hra
      obtain ⟨LB', hLB', hrb⟩ := Option.bind_eq_some_iff.mp o3_post.symm
      obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.mp hrb
      have hka1 : ka.val < ea.length := by scalar_tac
      have hkb1 : kb.val < eb.length := by scalar_tac
      have hka : ∃ h : ka.val < LA.deref.length,
          (LA.deref.val[ka.val]'h).val = location.val := by
        have hv : LA.deref.val = ea.val.map (fun x => x.1.1) := by rw [deref_val, hLA]
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hka1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l_post]
        simpa using ‹¬(l.1 != location) = true›
      have hkb : ∃ h : kb.val < LB.deref.length,
          (LB.deref.val[kb.val]'h).val = location.val := by
        have hv : LB.deref.val = eb.val.map (fun x => x.1.1) := by rw [deref_val, hLB]
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hkb1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l1_post]
        simpa using ‹¬(l1.1 != location) = true›
      have hE : ∀ s, elemF (leafBytes_blanket ae') s = s := fun s => by
        rw [elemF_blanket ae']
        have h1 : (Shared0T.Insts.CoreConvertAsRef
            (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s = ok s := rfl
        have h2 := Classical.choose_spec (ae' s)
        exact Eq.mp ok.injEq (h2.symm.trans h1)
      have hea : ka.val < XA.deref.val.length := by simp [deref_val, hXA]; exact hka1
      have heb : kb.val < XB.deref.val.length := by simp [deref_val, hXB]; exact hkb1
      have ea_eq : a = elemF (leafBytes_blanket ae') (XA.deref.val[ka.val]'hea) := by
        rw [hE, a_post]; simp [deref_val]
      have eb_eq : b2 = elemF (leafBytes_blanket ae') (XB.deref.val[kb.val]'heb) := by
        rw [hE, b2_post]; simp [deref_val]
      have differ : elemF (leafBytes_blanket ae') (XA.deref.val[ka.val]'hea) ≠
          elemF (leafBytes_blanket ae') (XB.deref.val[kb.val]'heb) := by
        rw [← ea_eq, ← eb_eq]; exact fun h => ‹¬b3 = true› (b3_post.mpr h)
      rw [ea_eq, eb_eq]
      step with extract_multi.spec law (leafBytes_blanket ae') location proofA.leaves.1 proofB.leaves.1
        proofA.inactive_peaks proofB.inactive_peaks _ _ LA' LB' fa fb hLA' hLB' hfa hfb
        (b4_post.mp ‹_›) ka.val kb.val hka hkb (fun h1 h2 => differ) hea heb
      obtain ⟨c, hc, coll⟩ := o4_post hea heb
      rw [hc]
      simp only
      rw [← ea_eq, ← eb_eq] at coll
      step*
    · simp
  · simp

end commonware_storage.merkle.formal
