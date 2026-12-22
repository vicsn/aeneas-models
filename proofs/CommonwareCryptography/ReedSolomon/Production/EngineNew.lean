module
public import CommonwareCryptography.ReedSolomon.Production.EngineSpecs
public import CommonwareCryptography.ReedSolomon.Production.Tables

/-! # `Scalar::new` returns an engine that the lane theorems accept

Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section

/-- `Scalar::new` returns, and its tables are the model's for the tables of `get_exp_log`. -/
theorem scalar_new_ok : ∃ (e : Eng) (t : ExpLog), engine.tables.get_exp_log = .ok t ∧
    engine.engine_scalar.Scalar.new = .ok e ∧ EngineOk e t := by
  obtain ⟨t, skew, mul16, T⟩ := prod_tables
  exact ⟨{ mul16, skew }, t, T.exp_log, T.scalar_new, T.model_exp_log, T.model_skew, T.mul16_entry⟩

end
end commonware_cryptography.reed_solomon.production
