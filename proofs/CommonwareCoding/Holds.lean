import LawfulCheck.Result
import LawfulCheck.Check
import CommonwareCoding.Completeness
import CommonwareCoding.Correct
import CommonwareCoding.Agree
import CommonwareCoding.AllOrNothing
import CommonwareCoding.Unique
import CommonwareCoding.Rejections
import CommonwareCoding.CheckBinds
import CommonwareCoding.CheckMatches
import CommonwareCoding.Order

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law of `lawful::laws`, from the theorems `<law>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std

namespace commonware_coding.reed_solomon.lawful.laws
open commonware_coding.reed_solomon.lawful

theorem encoded_shards_check.holds : law% encoded_shards_check := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply completeness.encoded_shards_check_true <;> assumption

theorem encoded_shards_decode.holds : law% encoded_shards_decode := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply correct.encoded_shards_decode_true <;> assumption

theorem decodes_agree.holds : law% decodes_agree := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply agree.decodes_agree_true <;> assumption

theorem decoding_is_all_or_nothing.holds : law% decoding_is_all_or_nothing := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply allornothing.decoding_is_all_or_nothing_true <;> assumption

theorem decode_commits_canonically.holds : law% decode_commits_canonically := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply unique.decode_commits_canonically_true <;> assumption

theorem forged_codeword_fails.holds : law% forged_codeword_fails := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply agree.forged_codeword_fails_true <;> assumption

theorem decode_rejects_other_commitments.holds : law% decode_rejects_other_commitments := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply rejections.decode_rejects_other_commitments_true <;> assumption

theorem check_binds.holds : law% check_binds := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply checkbinds.check_binds_true <;> assumption

theorem decode_ignores_order.holds : law% decode_ignores_order := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply order.decode_ignores_order_true <;> assumption

theorem decode_rejects_duplicates.holds : law% decode_rejects_duplicates := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply rejections.decode_rejects_duplicates_true <;> assumption

theorem check_matches_rules.holds : law% check_matches_rules := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply checkmatches.check_matches_rules_true <;> assumption

end commonware_coding.reed_solomon.lawful.laws
