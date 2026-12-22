module

public import CommonwareStorage.Merkle.Root

/-! # Production's root computation is the model of peak bagging

Proof that `Hasher::root_with_folded_peaks` and `Hasher::root` of `storage/src/merkle/hasher.rs`, called
on a nonempty slice of peaks, return exactly `commitF` of `foldPeaksN` (`Root.lean`) over the
`FamilyNodes` of the same hasher, for `Standard<H>` over a family and a cryptographic hasher whose
functions return (`CryptoReturns`). Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.hash_root
open commonware_storage.merkle.formal.environment.proof

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes
local notation "SI" => merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher
local notation "DE" => core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
local notation "ES" => core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT
local notation "II" => SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

/-- The functions of `Family` and cryptographic `Hasher` that the Merkle claims with `Standard<H>`
call return: hypotheses that `claim%` grants. -/
structure CryptoReturns {F H D PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (CHI : commonware_cryptography.Hasher H D) : Prop where
  max_leaves : ∃ v, FI.MAX_LEAVES = ok v
  domain : ∃ v, FI.DOMAIN = ok v
  next : ∀ it, ∃ v, FI.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst.next it = ok v
  location_to_position : ∀ l, ∃ v, FI.location_to_position l = ok v
  peaks : ∀ p, ∃ v, FI.peaks p = ok v
  children : ∀ p h, ∃ v, FI.children p h = ok v
  hash : ∀ parts, ∃ d, CHI.hash parts = ok d
  eq : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok v
  as_ref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref d = ok s
  deref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s

variable {F H D PT NT PHT : Type}

/-! ## `Standard<H>` is lawful -/

@[local step] theorem position_deref_spec {FI : merkle.Family F PT NT PHT}
    (p : merkle.position.Position F) :
    merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref FI p ⦃ x => x = p.1 ⦄ := by
  obtain ⟨i, u⟩ := p; simp [merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref]

/-- The loop of `FamilyNodes::peaks` returns: it stops once `MAX_PINNED_NODES` peaks are listed. -/
theorem peaks_loop_returns {FI : merkle.Family F PT NT PHT}
    (next : ∀ it, ∃ v,
      FI.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst.next it = ok v) :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 →
      FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop FI it start peaks
        ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨⟨o, it'⟩, ho⟩ := next it
    simp only [ho, bind_ok, uncurry_apply_pair]
    cases o with
    | none => simp
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨⟨o, it'⟩, ho⟩ := next it
    simp only [ho, bind_ok, uncurry_apply_pair]
    cases o with
    | none => simp
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [hlt]
      split
      · simp
      · step*
        have := congrArg List.length peaks1_post
        simp only [List.length_append, List.length_singleton] at this
        simp only [alloc.vec.Vec.length] at *
        omega

section Standard

variable {FI : merkle.Family F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}

theorem standard_hash_returns (ret : CryptoReturns FI CHI) (h : merkle.hasher.Standard H)
    (parts : Slice (Slice Std.U8)) :
    ∃ d, merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash FI CHI h parts =
      ok d :=
  ret.hash parts

theorem standard_root_bagging (h : merkle.hasher.Standard H) :
    merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.root_bagging FI CHI h =
      ok h.bagging := rfl

/-- `FamilyNodes::peaks` returns on every leaf count. -/
theorem nodes_peaks_returns (ret : CryptoReturns FI CHI)
    (nodes : merkle.formal.environment.proof.FamilyNodes F (merkle.hasher.Standard H))
    (leaves : Std.U64) :
    ∃ o, (NI FI (SI FI CHI)).peaks nodes leaves = ok o := by
  obtain ⟨m, hm⟩ := ret.max_leaves
  obtain ⟨p, hp⟩ := ret.location_to_position (leaves, ())
  obtain ⟨it, hit⟩ := ret.peaks p
  obtain ⟨o, ho, -⟩ := spec_exists
    (peaks_loop_returns ret.next 64 it 0#u64 (alloc.vec.Vec.new _) (by simp))
  dsimp only
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks
    merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid
  obtain ⟨m, _⟩ := m
  by_cases h : leaves.val ≤ m.val
  · exact ⟨o, by
      simp [merkle.location.Location.new, merkle.location.Location.as_u64, hm, h, hp, hit, ho,
        core.result.Result.ok]⟩
  · exact ⟨none, by
      simp [merkle.location.Location.new, merkle.location.Location.as_u64, hm, h,
        core.result.Result.ok]⟩

/-- The digests of `FamilyNodes` over `Standard<H>` are lawful. -/
theorem standard_lawful (ret : CryptoReturns FI CHI) (hasher : merkle.hasher.Standard H) :
    Lawful (NI FI (SI FI CHI))
      CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
      ({ hasher, family := () } :
        merkle.formal.environment.proof.FamilyNodes F (merkle.hasher.Standard H)) where
  children_ok p h := by
    obtain ⟨⟨⟨l, _⟩, ⟨r, _⟩⟩, hv⟩ := ret.children (p, ()) h
    exact ⟨(l, r), by
      simp only [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.children,
        merkle.position.Position.new, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref,
        bind_ok, uncurry_apply_pair, hv]⟩
  leaf_ok p e := by
    dsimp only
    unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.leaf_digest
    simp only [merkle.position.Position.new, bind_ok, uncurry_apply_pair]
    change ∃ d, merkle.hasher.Hasher.leaf_digest.default (SI FI CHI) hasher (p, ()) e = ok d
    unfold merkle.hasher.Hasher.leaf_digest.default
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    simp only [bind_ok, uncurry_apply_pair, lift]
    exact standard_hash_returns ret _ _
  node_ok p a b := by
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    dsimp only
    unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.node_digest
    simp only [merkle.position.Position.new, bind_ok, uncurry_apply_pair]
    change ∃ d, merkle.hasher.Hasher.node_digest.default (SI FI CHI) hasher (p, ()) a b = ok d
    unfold merkle.hasher.Hasher.node_digest.default
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    simp only [bind_ok, uncurry_apply_pair, lift, hsa, hsb]
    exact standard_hash_returns ret _ _
  fold_ok a b := by
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    change ∃ d, merkle.hasher.Hasher.fold.default (SI FI CHI) hasher a b = ok d
    unfold merkle.hasher.Hasher.fold.default
    simp only [bind_ok, uncurry_apply_pair, lift, hsa, hsb]
    exact standard_hash_returns ret hasher _
  commit_ok n i f := by
    obtain ⟨dom, hdom⟩ := ret.domain
    obtain ⟨sf, hsf⟩ := ret.deref f
    dsimp only
    unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.commit
    simp only [standard_root_bagging, hdom, hsf, bind_ok, uncurry_apply_pair, lift]
    cases hasher.bagging <;> simp only [merkle.Bagging.domain, bind_ok, uncurry_apply_pair] <;>
      split <;> exact standard_hash_returns ret _ _
  backward_ok := by
    dsimp only
    unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.backward
    simp [standard_root_bagging, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq]
  peaks_ok n := nodes_peaks_returns ret _ n
  as_ref_ok := ret.as_ref

end Standard

/-! ## The models on lists -/

section Models

variable {N : Type} {NS : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)} {nodes : N}
  (law : Lawful NS A nodes)

theorem foldFromN_all (l : List D) (acc : D) (i : Nat) :
    foldFromN law l acc i l.length = some ((l.drop i).foldl (foldF law) acc) := by
  by_cases h : i < l.length
  · rw [foldFromN, ite_eq_right (by omega), dite_eq_left h, foldFromN_all l _ (i + 1),
      List.drop_eq_getElem_cons h, List.foldl_cons]
  · rw [foldFromN, ite_eq_left (by omega), List.drop_eq_nil_of_le (by omega), List.foldl_nil]
termination_by l.length - i

/-- Folding past the end of the list fails. -/
theorem foldFromN_past (l : List D) (acc : D) (i e : Nat) (le : i ≤ l.length)
    (past : l.length < e) : foldFromN law l acc i e = none := by
  by_cases h : i < l.length
  · rw [foldFromN, ite_eq_right (by omega), dite_eq_left h, foldFromN_past l _ (i + 1) e (by omega) past]
  · rw [foldFromN, ite_eq_right (by omega), dite_eq_right h]
termination_by l.length - i

/-- Folding up to `m` and then to the end folds to the end. -/
theorem foldFromN_split (l : List D) (acc : D) (i m : Nat) (le : i ≤ m) (fits : m ≤ l.length) :
    (foldFromN law l acc i m).bind (fun a => foldFromN law l a m l.length) =
      foldFromN law l acc i l.length := by
  by_cases h : i < m
  · rw [foldFromN, ite_eq_right (by omega), dite_eq_left (by omega),
      foldFromN_split l _ (i + 1) m (by omega) fits]
    conv_rhs => rw [foldFromN, ite_eq_right (by omega), dite_eq_left (by omega)]
  · have : i = m := by omega
    subst this
    rw [foldFromN, ite_eq_left (by omega)]; rfl
termination_by m - i

/-- Bagging from the newest peak is a right fold. -/
theorem bagBackN_eq (l : List D) (i : Nat) (h : i < l.length) (init : List D) (last : D)
    (split : l.drop i = init ++ [last]) : bagBackN law l i h = init.foldr (foldF law) last := by
  rw [List.drop_eq_getElem_cons h] at split
  by_cases h2 : i + 1 < l.length
  · cases init with
    | nil =>
      have := congrArg List.length split
      simp at this; omega
    | cons x init =>
      simp only [List.cons_append, List.cons.injEq] at split
      rw [bagBackN, dite_eq_left h2, bagBackN_eq l (i + 1) h2 init last split.2, split.1]; rfl
  · rw [List.drop_eq_nil_of_le (by omega)] at split
    cases init with
    | nil => rw [bagBackN, dite_eq_right h2]; simpa using split
    | cons x init => simp at split
termination_by l.length - i

/-- What remains to fold once `l[..m]` is folded into `a`. -/
noncomputable def restN (l : List D) (back : Bool) (a : D) (m : Nat) : D :=
  if back then if h : m < l.length then foldF law a (bagBackN law l m h) else a
  else (l.drop m).foldl (foldF law) a

theorem foldPeaksN_eq (l : List D) (ne : l ≠ []) (toFold : Nat) :
    foldPeaksN law l toFold =
      (foldFromN law l (l[0]'(List.length_pos_iff.mpr ne)) 1 (1 + (toFold - 1))).map
        (fun a => restN law l (backwardF law) a (1 + (toFold - 1))) := by
  have pos := List.length_pos_iff.mpr ne
  have pre : (if toFold = 0 then 1 else toFold) = 1 + (toFold - 1) := by split <;> omega
  rw [foldPeaksN, dite_eq_right ne]
  simp only [pre]
  by_cases past : 1 + (toFold - 1) > l.length
  · rw [ite_eq_left past, foldFromN_past law l _ 1 _ pos past]; rfl
  · rw [ite_eq_right past]
    unfold restN
    cases backwardF law
    · simp only [Bool.false_eq_true, ↓reduceIte, ← foldFromN_split law l _ 1
        (1 + (toFold - 1)) (by omega) (by omega), foldFromN_all]
      cases foldFromN law l l[0] 1 (1 + (toFold - 1)) <;> rfl
    · simp only [↓reduceIte]
      cases foldFromN law l l[0] 1 (1 + (toFold - 1)) with
      | none => rfl
      | some a => simp only [Option.map_some]; split <;> rfl

end Models

/-! ## Production's loops, for any implementation of `merkle::hasher::Hasher` -/

section Loops

variable {HI : merkle.hasher.Hasher H F D PT NT PHT} {A : core.convert.AsRef D (Slice Std.U8)}
  {hasher : H}
  (law : Lawful (NI HI.FamilyInst HI) A
    ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

theorem hasher_fold_eq (a b : D) : HI.fold hasher a b = ok (foldF law a b) :=
  Classical.choose_spec (law.fold_ok a b)

theorem nodes_commit_eq (n : Std.U64) (i : Std.Usize) (f : D) :
    (NI HI.FamilyInst HI).commit { hasher, family := () } n i f = ok (commitF law n i f) :=
  Classical.choose_spec (law.commit_ok n i f)

theorem backwardF_eq {b : merkle.Bagging} (hb : HI.root_bagging hasher = ok b) :
    backwardF law = match b with | .ForwardFold => false | .BackwardFold => true := by
  have h : (NI HI.FamilyInst HI).backward { hasher, family := () } = ok (backwardF law) :=
    Classical.choose_spec law.backward_ok
  dsimp only at h
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.backward at h
  simp only [hb, bind_ok, uncurry_apply_pair, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq] at h
  cases b <;> simp_all [merkle.Bagging.read_discriminant]

theorem slice_next_some (s : Slice D) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i } =
      ok (some s.val[i], { slice := s, i := i + 1 }) := by
  have h' : i < s.len.val := by scalar_tac
  simp only [core.slice.iter.IteratorSliceIter.next, h', ↓reduceDIte]
  rfl

theorem slice_next_none (s : Slice D) (i : Nat) (h : ¬i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i } = ok (none, { slice := s, i }) := by
  have h' : ¬i < s.len.val := by scalar_tac
  simp only [core.slice.iter.IteratorSliceIter.next, h', ↓reduceDIte]

/-- The forward loop folds the remaining peaks, oldest first. -/
theorem forward_loop_eq (s : Slice D) (i : Nat) (acc : D) :
    merkle.hasher.Hasher.root_with_folded_peaks.default_loop0_loop0 HI (DE D)
      { slice := s, i } hasher acc = ok ((s.val.drop i).foldl (foldF law) acc) := by
  rw [merkle.hasher.Hasher.root_with_folded_peaks.default_loop0_loop0]
  by_cases h : i < s.val.length
  · simp only [slice_next_some s i h, bind_ok, uncurry_apply_pair, hasher_fold_eq law]
    rw [forward_loop_eq s (i + 1), List.drop_eq_getElem_cons h, List.foldl_cons]
  · simp only [slice_next_none s i h, bind_ok, uncurry_apply_pair]
    rw [List.drop_eq_nil_of_le (by omega), List.foldl_nil]
termination_by s.val.length - i

/-- `next_back` takes the last of the remaining peaks. -/
theorem next_back_some (s : Slice D) (i : Nat) (init : List D) (last : D)
    (split : s.val.drop i = init ++ [last]) :
    ∃ s' : Slice D, s'.val.drop i = init ∧
      core.slice.iter.IteratorSliceIter.next_back { slice := s, i } =
        ok (some last, { slice := s', i }) := by
  have len := congrArg List.length split
  simp only [List.length_drop, List.length_append, List.length_singleton] at len
  obtain ⟨⟨o, ⟨s', i'⟩⟩, eq, ho, hs, hi⟩ := spec_exists
    (core.slice.iter.IteratorSliceIter.next_back.spec { slice := s, i } (by simp only; omega))
  simp only at ho hs hi
  subst hi
  refine ⟨s', ?_, ?_⟩
  · rw [hs, List.drop_take, split, show s.val.length - 1 - i' = init.length by omega]
    simp
  · have : s.val.getLast? = some last := by
      rw [← List.take_append_drop i' s.val, split, ← List.append_assoc]; simp
    rw [eq, ho, this]

theorem next_back_none (s : Slice D) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next_back { slice := s, i } =
      ok (none, { slice := s, i }) := by
  have h' : ¬i < s.val.length := by simpa using h
  simp only [core.slice.iter.IteratorSliceIter.next_back, h', ↓reduceDIte]

variable {I : Type} (CI : core.iter.traits.collect.IntoIterator I D (core.slice.iter.Iter D))

/-- The fold inside `reduce` bags the remaining peaks, newest first. -/
theorem backward_loop_eq (C : core.marker.Copy D) (init : List D) :
    ∀ (s : Slice D) (i : Nat) (acc : D), s.val.drop i = init →
      core.iter.traits.iterator.Iterator.fold_loop
        (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
          (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator (DE D)) C)
        (merkle.hasher.Hasher.root_with_folded_peaks.closure_1.Insts.CoreOpsFunctionFnMutPairClause0_Digest
          HI CI (DE D))
        ⟨⟨{ slice := s, i }⟩⟩ acc hasher = ok (init.foldr (foldF law) acc) := by
  induction init using List.reverseRecOn with
  | nil =>
    intro s i acc h
    rw [core.iter.traits.iterator.Iterator.fold_loop]
    simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, next_back_none s i h]
  | append_singleton init last ih =>
    intro s i acc h
    obtain ⟨s', hs', eq⟩ := next_back_some s i init last h
    rw [core.iter.traits.iterator.Iterator.fold_loop]
    simp only [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, eq, bind_ok, uncurry_apply_pair,
      merkle.hasher.Hasher.root_with_folded_peaks.closure_1.Insts.CoreOpsFunctionFnMutPairClause0_Digest.call_mut,
      hasher_fold_eq law]
    rw [ih s' i _ hs', List.foldr_append]
    rfl

/-- `rev().copied().reduce(..)` bags the remaining peaks, if any. -/
theorem reduce_eq (C : core.marker.Copy D) (s : Slice D) (i : Nat) :
    core.iter.traits.iterator.Iterator.reduce.default
      (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
        (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator (DE D)) C)
      (merkle.hasher.Hasher.root_with_folded_peaks.closure_1.Insts.CoreOpsFunctionFnMutPairClause0_Digest
        HI CI (DE D))
      ⟨⟨{ slice := s, i }⟩⟩ hasher =
      ok (if h : i < s.val.length then some (bagBackN law s.val i h) else none) := by
  unfold core.iter.traits.iterator.Iterator.reduce.default
  by_cases h : i < s.val.length
  · obtain ⟨init, last, split⟩ : ∃ init last, s.val.drop i = init ++ [last] :=
      ⟨_, _, (List.dropLast_append_getLast (l := s.val.drop i) (by simpa using h)).symm⟩
    obtain ⟨s', hs', eq⟩ := next_back_some s i init last split
    simp only [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, eq, bind_ok, uncurry_apply_pair,
      backward_loop_eq law CI C init s' i last hs', h, ↓reduceDIte,
      bagBackN_eq law s.val i h init last split]
  · simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      next_back_none s i (by simpa using h), h]

/-- The main loop folds `k` more peaks, then the rest in the order of the bagging, and commits. -/
theorem main_loop_eq (deref : ∀ d, ∃ s, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s)
    {b : merkle.Bagging} (hb : HI.root_bagging hasher = ok b)
    {dom tag : Std.U8} (hdom : HI.FamilyInst.DOMAIN = ok dom) (htag : b.domain = ok tag)
    (leaves : merkle.location.Location F) (committed : Std.Usize) (s : Slice D) (k : Nat) :
    ∀ (r : core.ops.range.Range Std.Usize) (i : Nat) (acc : D),
      r.end.val - r.start.val = k → i ≤ s.val.length →
      merkle.hasher.Hasher.root_with_folded_peaks.default_loop0 HI CI (DE D) r hasher leaves
        committed b (Array.make 2#usize [dom, tag]) { slice := s, i } acc =
        ok ((foldFromN law s.val acc i (i + k)).map fun a =>
          commitF law leaves.1 committed (restN law s.val (backwardF law) a (i + k))) := by
  obtain ⟨leaves, _⟩ := leaves
  induction k with
  | zero =>
    intro r i acc hr hi
    obtain ⟨⟨o, r'⟩, eq, ho, -⟩ := spec_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    subst ho
    rw [merkle.hasher.Hasher.root_with_folded_peaks.default_loop0.eq_def, eq, foldFromN,
      ite_eq_left (by omega)]
    have commit : ∀ f, _ := fun f => nodes_commit_eq law leaves committed f
    dsimp only at commit
    unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.commit
      at commit
    simp only [hb, htag, hdom, bind_ok, uncurry_apply_pair, lift] at commit
    rw [backwardF_eq law hb]
    unfold restN
    cases b with
    | ForwardFold =>
      simp only [bind_ok, uncurry_apply_pair, forward_loop_eq law, lift, Nat.add_zero,
        merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref, Bool.false_eq_true,
        ↓reduceIte, Option.map_some]
      generalize List.foldl _ _ _ = f
      have c := commit f
      obtain ⟨sf, hsf⟩ := deref f
      simp only [hsf, bind_ok, uncurry_apply_pair] at c ⊢
      split <;> simp_all
    | BackwardFold =>
      simp only [bind_ok, uncurry_apply_pair, lift, Nat.add_zero, reduce_eq law CI,
        core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default,
        core.iter.traits.iterator.Iterator.copied.default,
        merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref,
        ↓reduceIte, Option.map_some]
      by_cases h : i < s.val.length
      · simp only [h, ↓reduceDIte, core.option.Option.map_or,
          merkle.hasher.Hasher.root_with_folded_peaks.closure_2.Insts.CoreOpsFunctionFnOnceTupleClause0_DigestClause0_Digest.call_once,
          hasher_fold_eq law, bind_ok, uncurry_apply_pair]
        generalize foldF law acc _ = f
        have c := commit f
        obtain ⟨sf, hsf⟩ := deref f
        simp only [hsf, bind_ok, uncurry_apply_pair] at c ⊢
        split <;> simp_all
      · simp only [h, ↓reduceDIte, core.option.Option.map_or, bind_ok, uncurry_apply_pair]
        have c := commit acc
        obtain ⟨sf, hsf⟩ := deref acc
        simp only [hsf, bind_ok, uncurry_apply_pair] at c ⊢
        split <;> simp_all
  | succ k ih =>
    intro r i acc hr hi
    obtain ⟨⟨o, r'⟩, eq, ho, hs, he⟩ := spec_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec r (by omega))
    subst ho
    rw [merkle.hasher.Hasher.root_with_folded_peaks.default_loop0.eq_def, eq, foldFromN,
      ite_eq_right (by omega)]
    by_cases h : i < s.val.length
    · simp only [bind_ok, uncurry_apply_pair, slice_next_some s i h,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hasher_fold_eq law]
      rw [ih r' (i + 1) _ (by rw [hs, he]; omega) (by omega), dite_eq_left h,
        show i + 1 + k = i + (k + 1) by omega]
    · simp only [bind_ok, uncurry_apply_pair, slice_next_none s i h,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch_none,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_eq]
      rw [dite_eq_right h]; rfl

/-- The default `root_with_folded_peaks` computes `commitF` of `foldPeaksN` on nonempty peaks. -/
theorem root_with_folded_peaks_default_eq
    (deref : ∀ d, ∃ s, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s)
    (bagging : ∃ b, HI.root_bagging hasher = ok b) (domain : ∃ d, HI.FamilyInst.DOMAIN = ok d)
    (leaves : merkle.location.Location F) (toFold committed : Std.Usize) (peaks : Slice D)
    (ne : peaks.val ≠ []) (input : I) (into : CI.into_iter input = ok { slice := peaks, i := 0 }) :
    merkle.hasher.Hasher.root_with_folded_peaks.default HI CI (DE D) hasher leaves toFold
      committed input =
      ok ((foldPeaksN law peaks.val toFold.val).map (commitF law leaves.1 committed)) := by
  have pos := List.length_pos_iff.mpr ne
  obtain ⟨b, hb⟩ := bagging
  obtain ⟨dom, hdom⟩ := domain
  obtain ⟨tag, htag⟩ : ∃ tag, b.domain = ok tag := by cases b <;> exact ⟨_, rfl⟩
  unfold merkle.hasher.Hasher.root_with_folded_peaks.default
  simp only [hb, htag, hdom, into, bind_ok, uncurry_apply_pair, slice_next_some peaks 0 pos, lift]
  rw [main_loop_eq law CI deref hb hdom htag leaves committed peaks (toFold.val - 1) _ (0 + 1) _
    (by simp [core.num.Usize.saturating_sub_val_spec]) (by omega), foldPeaksN_eq law _ ne,
    Option.map_map]
  rfl

/-- The default `root` calls `root_with_folded_peaks` and turns `None` into an error. -/
theorem root_default_eq (leaves : merkle.location.Location F) (inactive : Std.Usize)
    (peaks : Slice D) (o : Option D)
    (h : HI.root_with_folded_peaks
      (core.iter.traits.collect.IntoIterator.Blanket (ES D).iteratorInst) (DE D) hasher leaves
      inactive inactive { slice := peaks, i := 0 } = ok o) :
    ∃ e, merkle.hasher.Hasher.root.default HI (II D) (ES D) (DE D) hasher leaves inactive peaks =
      ok (match o with | some d => .Ok d | none => .Err e) := by
  have into : (II D).into_iter peaks = ok { slice := peaks, i := 0 } := rfl
  obtain ⟨n, hn, -⟩ := spec_exists
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len.spec
      { slice := peaks, i := 0 })
  refine ⟨merkle.Error.InvalidInactivePeaks inactive n, ?_⟩
  unfold merkle.hasher.Hasher.root.default
  simp only at into hn h
  simp only [into, hn, h, bind_ok]
  cases o <;> rfl

end Loops

/-! ## `Standard<H>` -/

section Production

variable {FI : merkle.Family F PT NT PHT} {CHI : commonware_cryptography.Hasher H D}

/-- `Standard<H>` does not override `root_with_folded_peaks`. -/
theorem standard_root_with_folded_peaks_eq {I J : Type}
    (CI : core.iter.traits.collect.IntoIterator I D J)
    (DI : core.iter.traits.double_ended.DoubleEndedIterator J D) :
    (SI FI CHI).root_with_folded_peaks CI DI =
      merkle.hasher.Hasher.root_with_folded_peaks.default (SI FI CHI) CI DI := by
  with_unfolding_all rfl

/-- `Standard<H>` does not override `root`. -/
theorem standard_root_eq {I J : Type} (CI : core.iter.traits.collect.IntoIterator I D J)
    (EI : core.iter.traits.exact_size.ExactSizeIterator J D)
    (DI : core.iter.traits.double_ended.DoubleEndedIterator J D) :
    (SI FI CHI).root CI EI DI = merkle.hasher.Hasher.root.default (SI FI CHI) CI EI DI := by
  with_unfolding_all rfl

/-- `Standard<H>::root_with_folded_peaks` commits to the peaks as `foldPeaksN` folds them. -/
theorem standard_root_with_folded_peaks.spec (ret : CryptoReturns FI CHI)
    (hasher : merkle.hasher.Standard H) (leaves : merkle.location.Location F)
    (inactive_to_fold committed_inactive : Std.Usize) (peaks : Slice D) (ne : peaks.val ≠ []) :
    (SI FI CHI).root_with_folded_peaks (II D) (DE D) hasher leaves inactive_to_fold
      committed_inactive peaks ⦃ o =>
        o = (foldPeaksN (standard_lawful ret hasher) peaks.val inactive_to_fold.val).map
          (commitF (standard_lawful ret hasher) leaves.1 committed_inactive) ⦄ := by
  rw [standard_root_with_folded_peaks_eq,
    root_with_folded_peaks_default_eq (HI := SI FI CHI) (standard_lawful ret hasher) (II D)
      ret.deref ⟨_, rfl⟩ ret.domain leaves inactive_to_fold committed_inactive peaks ne peaks rfl]
  simp

/-- `Standard<H>::root` commits to the peaks as `foldPeaksN` folds them, and rejects a number of
inactive peaks that `foldPeaksN` rejects. -/
theorem standard_root.spec (ret : CryptoReturns FI CHI)
    (hasher : merkle.hasher.Standard H) (leaves : merkle.location.Location F)
    (inactive_peaks : Std.Usize) (peaks : Slice D) (ne : peaks.val ≠ []) :
    (SI FI CHI).root (II D) (ES D) (DE D) hasher leaves inactive_peaks peaks ⦃ r =>
      match (foldPeaksN (standard_lawful ret hasher) peaks.val inactive_peaks.val).map
          (commitF (standard_lawful ret hasher) leaves.1 inactive_peaks) with
      | some d => r = .Ok d
      | none => ∃ e, r = .Err e ⦄ := by
  have h := root_with_folded_peaks_default_eq (HI := SI FI CHI) (standard_lawful ret hasher)
    (core.iter.traits.collect.IntoIterator.Blanket (ES D).iteratorInst)
    ret.deref ⟨_, rfl⟩ ret.domain leaves inactive_peaks inactive_peaks peaks ne _ rfl
  rw [← standard_root_with_folded_peaks_eq] at h
  obtain ⟨e, he⟩ := root_default_eq leaves inactive_peaks peaks _ h
  rw [standard_root_eq, he]
  cases (foldPeaksN (standard_lawful ret hasher) peaks.val inactive_peaks.val).map
    (commitF (standard_lawful ret hasher) leaves.1 inactive_peaks) <;> simp

end Production

end commonware_storage.merkle.formal.hash_root
