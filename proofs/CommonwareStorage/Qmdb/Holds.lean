import LawfulCheck.Check
import CommonwareStorage.Qmdb.WalkReach
import CommonwareStorage.Qmdb.Index
import CommonwareStorage.Qmdb.Exclusion

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, `index_formal::claims` and
`ordered::formal::claims`, from the proofs in `WalkReach.lean`, `Index.lean` and
`Exclusion.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this
file is not a module.
-/

open Aeneas Aeneas.Std Result LawfulCheck

namespace commonware_storage.qmdb.floor.formal

namespace claims

theorem walk_keeps_floor.holds : claim% walk_keeps_floor := by
  intro F _ _ _ merkleFamilyInst input; intros
  exact ok_true (walk_keeps_floor_true merkleFamilyInst input)

end claims
end commonware_storage.qmdb.floor.formal

namespace commonware_storage.index.formal.claims

theorem chain_visits.holds : claim% chain_visits := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (chain_visits_true BI DI ext env (by assumption) input)

theorem update_replaces.holds : claim% update_replaces := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (update_replaces_true BI DI ext env (by assumption) input)

theorem insert_follows.holds : claim% insert_follows := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (insert_follows_true BI DI ext env (by assumption) (by assumption)
    (by assumption) input)

theorem delete_removes.holds : claim% delete_removes := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (delete_removes_true BI DI ext env (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) input)

end commonware_storage.index.formal.claims

namespace commonware_storage.qmdb.current.ordered.formal.claims

theorem exclusion_sound.holds : claim% exclusion_sound := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_sound_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

theorem exclusion_complete.holds : claim% exclusion_complete := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_complete_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

theorem commit_excludes_at_own_floor.holds : claim% commit_excludes_at_own_floor := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root metadata input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (commit_excludes_at_own_floor_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root metadata input)

end commonware_storage.qmdb.current.ordered.formal.claims
