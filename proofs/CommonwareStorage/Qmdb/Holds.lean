import LawfulCheck.Check
import CommonwareStorage.Qmdb.WalkReach
import CommonwareStorage.Qmdb.Index
import CommonwareStorage.Qmdb.Exclusion

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law of `lawful::laws`, `index_lawful::laws` and
`ordered::lawful::laws`, from the proofs in `WalkReach.lean`, `Index.lean` and
`Exclusion.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this
file is not a module.
-/

open Aeneas Aeneas.Std Result LawfulCheck

namespace commonware_storage.qmdb.floor.lawful

namespace laws

theorem walk_keeps_floor.holds : law% walk_keeps_floor := by
  intro F _ _ _ merkleFamilyInst input; intros
  exact ok_true (walk_keeps_floor_true merkleFamilyInst input)

end laws
end commonware_storage.qmdb.floor.lawful

namespace commonware_storage.index.lawful.laws

theorem chain_visits.holds : law% chain_visits := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (chain_visits_true BI DI ext env (by assumption) input)

theorem update_replaces.holds : law% update_replaces := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (update_replaces_true BI DI ext env (by assumption) input)

theorem insert_follows.holds : law% insert_follows := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (insert_follows_true BI DI ext env (by assumption) (by assumption)
    (by assumption) input)

theorem delete_removes.holds : law% delete_removes := by
  intro S H BI DI ext env input; intros
  simp only [← exists_ok_iff_spec] at *
  exact ok_true (delete_removes_true BI DI ext env (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) input)

end commonware_storage.index.lawful.laws

namespace commonware_storage.qmdb.current.ordered.lawful.laws

theorem exclusion_sound.holds : law% exclusion_sound := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_sound_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

theorem exclusion_complete.holds : law% exclusion_complete := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_complete_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

theorem commit_excludes_at_own_floor.holds : law% commit_excludes_at_own_floor := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root metadata input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver _ _ _ _ _ _ _ _
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (commit_excludes_at_own_floor_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root metadata input)

end commonware_storage.qmdb.current.ordered.lawful.laws
