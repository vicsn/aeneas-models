module

public import CommonwareCoding.ModelSpec

/-! # Production's `check` matches the model's

Proves `check_matches_rules` of `coding/src/reed_solomon/formal/claims.rs`: production's public
`Scheme::check` and `rules::check` on production's hasher and Merkle tree make the same tests in
the same order and call the same functions on the same arguments. Checked; nothing here is
trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_coding.reed_solomon.formal.checkmatches
open modelspec

theorem from_eq_cast (n : Std.U16) : core.convert.num.FromU32U16.from n = UScalar.cast .U32 n := by rfl

/-- The total of a configuration fits a `u32`. -/
theorem total_shards_ok (c : Config) : ∃ t, Config.total_shards c = ok t := by
  have h : Config.total_shards c ⦃ _ => True ⦄ := by
    simp only [Config.total_shards, core.num.nonzero.NonZero.get, from_eq_cast, bind_tc_ok, Std.bind_ok]
    step*
  obtain ⟨t, ht, -⟩ := ok_of_spec h
  exact ⟨t, ht⟩

theorem bytes_clone_ok (b : bytes.bytes.Bytes) :
    bytes.bytes.Bytes.Insts.CoreCloneClone.clone b = ok b := by
  have h := basic.vec_clone b.data
  simp only [core.clone.CloneallocvecVec] at h
  simp [bytes.bytes.Bytes.Insts.CoreCloneClone.clone, h]

theorem bytes_eq_ok (b : bytes.bytes.Bytes) :
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq b b = ok true := by
  have h := vec_eq_ok b.data b.data
  simp only [core.cmp.PartialEqVec] at h
  simp [bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq, h]

theorem same_digest_ok {D : Type} (di : commonware_cryptography.Digest D) (a : D)
    (h : ∀ a, ∃ v,
      di.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref a = ok v) :
    formal.claims.terms.same_digest di a a = ok true := by
  obtain ⟨v, hv⟩ := h a
  simp [formal.claims.terms.same_digest, hv, LawfulCheck.slice_eq_u8_ok]

theorem check_matches_rules_true {H D : Type} (hi : commonware_cryptography.Hasher H D)
    (ext : Externals) (input : formal.claims.inputs.CheckMatchesRules D)
    (hr : ∀ a, ∃ v, hi.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref a
      = ok v)
    (hh : ∀ {T : Type} (s : commonware_parallel.Strategy T) (a : Slice (Slice Std.U8)) (t : T),
      ∃ v, hi.hash_across s a t = ok v)
    (hv : ∀ {D H : Type} (di : commonware_cryptography.Digest D)
      (hi : commonware_cryptography.Hasher H D) (p : commonware_storage.bmt.Proof D)
      (i : Std.U32) (d r : D), ∃ v, ext.bmt_Proof_verify_element_inclusion di hi p i d r = ok v) :
    formal.claims.check_matches_rules hi ext input = ok true := by
  rcases input with ⟨config, root, index, ⟨shard, sidx, proof⟩⟩
  obtain ⟨total, htotal⟩ := total_shards_ok config
  obtain ⟨r, hr'⟩ : ∃ r, core.convert.num.TryFromU16U32.try_from total = ok r := by
    unfold core.convert.num.TryFromU16U32.try_from core.num.tryFromUScalar
    split <;> exact ⟨_, rfl⟩
  obtain ⟨digest, hdigest⟩ := hh commonware_parallel.Sequential.Insts.Commonware_parallelStrategy
    (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref shard.data])) ()
  have hsame := fun a => same_digest_ok hi.DigestInst a hr
  unfold formal.claims.check_matches_rules
    reed_solomon.ReedSolomon.Insts.Commonware_codingSchemeClause0_DigestChunkCheckedChunkError.check
    reed_solomon.total_shards
  simp only [htotal, hr', bind_tc_ok, Std.bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
      reed_solomon.total_shards.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]
  | Ok n =>
    obtain ⟨rv, hrv⟩ := hv hi.DigestInst hi proof (UScalar.cast .U32 index) digest root
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      Std.bind_ok, reed_solomon.check_chunk, reed_solomon.check_metadata,
      environment.rules.check, environment.rules.check_metadata, environment.rules.check_digest,
      environment.production.Checker.new]
    have hdr : bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref shard =
      ok (alloc.vec.Vec.deref shard.data) := rfl
    have hpl : bytes.bytes.Bytes.len shard = ok (alloc.vec.Vec.len shard.data) := rfl
    have hlen : Slice.len (alloc.vec.Vec.deref shard.data) = alloc.vec.Vec.len shard.data := by
      apply UScalar.eq_of_val_eq; simp
    obtain ⟨m, hm, hmv⟩ : ∃ m, alloc.vec.Vec.len shard.data % 2#usize = ok m ∧
        m.val = (alloc.vec.Vec.len shard.data).val % 2 := by
      have h : alloc.vec.Vec.len shard.data % 2#usize ⦃ m =>
          m.val = (alloc.vec.Vec.len shard.data).val % 2 ⦄ := by step*
      exact ok_of_spec h
    have hmul : core.num.Usize.is_multiple_of (alloc.vec.Vec.len shard.data) 2#usize =
        ok (decide (m = 0#usize)) := by
      have : (m = 0#usize) ↔ (alloc.vec.Vec.len shard.data).val % 2 = 0 := by
        rw [← hmv]; constructor
        · intro h; simp [h]
        · intro h; apply UScalar.eq_of_val_eq; simpa using h
      simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, this, beq_eq_decide]
    simp only [environment.production.Checker.Insts.Commonware_codingReed_solomonFormalEnvironmentRulesBackendBytesClause0_DigestTupleProof.bytes,
      environment.production.Checker.Insts.Commonware_codingReed_solomonFormalEnvironmentRulesBackendBytesClause0_DigestTupleProof.leaves,
      environment.production.Checker.Insts.Commonware_codingReed_solomonFormalEnvironmentRulesBackendBytesClause0_DigestTupleProof.hash,
      environment.production.Checker.Insts.Commonware_codingReed_solomonFormalEnvironmentRulesBackendBytesClause0_DigestTupleProof.verify,
      reed_solomon.SchemeReedSolomonClause0_DigestChunkCheckedChunkError.check.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Digest.call_once,
      reed_solomon.check_chunk.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      reed_solomon.Error.Insts.CoreConvertFromError.from, reed_solomon.CheckedChunk.new,
      core.convert.IntoFrom.into, core.convert.FromSame, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      hdr, hpl, hlen, hm, hmul, from_eq_cast, lift, hdigest, hrv, bytes_clone_ok, bind_tc_ok, Std.bind_ok]
    by_cases h1 : index ≥ n
    · simp [h1, formal.claims.terms.same_rejection]
    by_cases h2 : alloc.vec.Vec.len shard.data = 0#usize
    · simp [h1, h2, formal.claims.terms.same_rejection]
    by_cases h3 : m = 0#usize
    swap
    · simp [h1, h2, h3, formal.claims.terms.same_rejection]
    by_cases h4 : proof.leaf_count = UScalar.cast .U32 n
    swap
    · simp [h1, h2, h3, h4, formal.claims.terms.same_rejection]
    by_cases h5 : sidx = index
    swap
    · simp [h1, h2, h3, h4, h5, formal.claims.terms.same_rejection]
    cases rv <;>
      simp [h1, h2, h3, h4, h5, core.result.Result.is_ok, bytes_eq_ok, hsame, hdr,
        hdigest, hrv, bytes_clone_ok,
        formal.claims.terms.same_rejection]

end commonware_coding.reed_solomon.formal.checkmatches
