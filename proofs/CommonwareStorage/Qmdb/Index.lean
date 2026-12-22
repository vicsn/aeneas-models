module

public import CommonwareStorage.Qmdb.IndexValues
public import CommonwareStorage.Qmdb.IndexCursor

/-! # The claims about a translated key's chain

Proves `chain_visits`, `update_replaces` and `insert_appends` of `storage/src/index/formal/claims.rs`
from the specs in `IndexCursor.lean` and `IndexValues.lean`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace commonware_storage.index.formal
open claims.terms environment.harness

variable {S H : Type} (BI : core.hash.BuildHasher S H) (DI : core.default.Default S)
  (ext : Externals) (env : Metrics) (hdef : ∃ h, DI.default = ok h)
include hdef

theorem chain_visits_true (input : claims.inputs.Chain) :
    claims.chain_visits BI DI ext env input ⦃ r => r = true ⦄ := by
  obtain ⟨h, hd⟩ := hdef
  unfold claims.chain_visits
  dsimp only
  step with too_long_spec as ⟨b, b_post⟩
  split
  · simp
  rename_i hb
  have hf : input.chain.val.length + 2 ≤ Usize.max := by
    simpa using b_post (by simpa using hb)
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with values_spec BI input.head input.key input.chain h (by omega) as ⟨expected, expected_post⟩
  step with visit_spec BI ext DI hd env input hf as ⟨walked, walked_post⟩
  step with vec_clone_spec as ⟨back, back_post⟩
  have hl : back.val.length < Usize.max := by rw [back_post, expected_post]; simp; omega
  step as ⟨back1, back1_post⟩
  have hlen : alloc.vec.Vec.len expected > 0#usize := by
    have : (alloc.vec.Vec.len expected).val = input.chain.val.length + 1 := by
      simp [expected_post]
    scalar_tac
  have hix : expected.index_usize 0#usize = ok input.head := by
    simp [alloc.vec.Vec.index_usize, expected_post, orderM]
  simp only [hlen, if_true, alloc.vec.Vec.index_slice_index, hix, bind_tc_eq, bind_ok, if_true]
  apply same_values_spec
  simp [walked_post, back1_post, back_post, expected_post]

theorem update_replaces_true (input : claims.inputs.UpdateReplaces) :
    claims.update_replaces BI DI ext env input ⦃ r => r = true ⦄ := by
  obtain ⟨h, hd⟩ := hdef
  obtain ⟨chain, steps, new⟩ := input
  unfold claims.update_replaces
  dsimp only
  step with too_long_spec as ⟨b, b_post⟩
  split
  · simp
  rename_i hb
  have hf : chain.chain.val.length + 2 ≤ Usize.max := by
    simpa using b_post (by simpa using hb)
  split
  · simp
  rename_i h0
  have h0 : 1 ≤ steps.val := by scalar_tac
  step as ⟨i1, i1_post⟩
  split
  · simp
  rename_i hle
  have hle : steps.val ≤ chain.chain.val.length + 1 := by
    simp at i1_post; scalar_tac
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with values_spec BI chain.head chain.key chain.chain h (by omega) as ⟨expected, expected_post⟩
  obtain ⟨i2, hi2, i2_post⟩ := usize_sub_one steps (by omega)
  simp only [hi2, bind_tc_eq, bind_ok, uncurry_apply_pair]
  have hlt : i2.val < expected.length := by
    simp only [alloc.vec.Vec.length, expected_post, orderM_length]; omega
  obtain ⟨⟨x, back⟩, hm, -, hback⟩ := LawfulCheck.exists_of_spec
    (alloc.vec.Vec.index_mut_usize_spec expected i2 hlt)
  simp only [alloc.vec.Vec.index_mut_slice_index, hm, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with updated_spec BI ext DI hd env chain steps new h0 hle as ⟨o, ov, head', c', ho, hov, hv⟩
  subst ho hov
  dsimp only
  have hcl : c'.val.length = chain.chain.val.length := by
    simpa using congrArg List.length hv
  step with values_spec BI head' chain.key c' h (by omega) as ⟨v, v_post⟩
  apply same_values_spec
  simp [v_post, hv, hback, expected_post, i2_post]

theorem insert_appends_true
    (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref r = ok g)
    (hinc : ∀ g, ∃ v, ext.metrics_gauge_Gauge_inc g = ok v)
    (input : claims.inputs.InsertAppends) :
    claims.insert_appends BI DI ext env input ⦃ r => r = true ⦄ := by
  obtain ⟨h, hd⟩ := hdef
  obtain ⟨chain, new⟩ := input
  unfold claims.insert_appends
  dsimp only
  step with too_long_spec as ⟨b, b_post⟩
  split
  · simp
  rename_i hb
  have hf : chain.chain.val.length + 2 ≤ Usize.max := by
    simpa using b_post (by simpa using hb)
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with values_spec BI chain.head chain.key chain.chain h (by omega) as ⟨expected, expected_post⟩
  have hl : expected.val.length < Usize.max := by rw [expected_post]; simp; omega
  step as ⟨expected1, expected1_post⟩
  step with appended_spec BI ext DI hd env chain hde hinc new (by omega) as ⟨o, ov, c', ho, hov, hv⟩
  subst ho hov
  dsimp only
  step with values_spec BI chain.head chain.key c' h (by rw [hv]; simp; omega) as ⟨v, v_post⟩
  apply same_values_spec
  simp [v_post, hv, expected1_post, expected_post, orderM]

end commonware_storage.index.formal
