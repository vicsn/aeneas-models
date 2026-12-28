module
public import CommonwareCryptography.ReedSolomon.Production.Skew
public import CommonwareCryptography.ReedSolomon.Production.Mul16
public import CommonwareCryptography.ReedSolomon.Production.Walsh

/-! # Production's tables

What the public table getters return, on one set of tables: the values that the model's builders
return. `ProdTables` collects them. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.scalar
open commonware_cryptography.reed_solomon.skew
@[expose] public section

/-- Production's tables: the logarithms `t`, the skew table and the multiplication tables, which
are the model's. -/
structure ProdTables (t : engine.tables.ExpLog) (skew : SkewT) (mul16 : Mul16T) : Prop where
  exp_log : engine.tables.get_exp_log = .ok t
  model_exp_log : lawful.environment.model.tables.new_exp_log = .ok t
  table : TableSpec t.exp t.log
  get_skew : engine.tables.get_skew = .ok skew
  model_skew : lawful.environment.model.tables.new_skew t.exp t.log = .ok skew
  skew_spec : SkewSpec t.log skew
  get_mul16 : engine.tables.get_mul16 = .ok mul16
  lut : ∀ log_m : Std.U16, ∃ lut : Lut, mul16.val[log_m.val]! = lut ∧
    Array.index_usize mul16 (UScalar.cast .Usize log_m) = .ok lut ∧
    lawful.environment.model.tables.mul16_entry log_m t.exp t.log = .ok lut ∧
    LutSpec lut log_m.val
  scalar_new : engine.engine_scalar.Scalar.new = .ok { mul16, skew }

/-- Entry `l` of the multiplication tables is the model's. -/
theorem ProdTables.mul16_entry {t : engine.tables.ExpLog} {skew : SkewT} {mul16 : Mul16T}
    (T : ProdTables t skew mul16) (l : Std.U16) :
    lawful.environment.model.tables.mul16_entry l t.exp t.log = .ok (mul16.val[l.val]!) := by
  obtain ⟨lut, h1, _, h2, _⟩ := T.lut l
  rw [h1, h2]

/-- Every getter returns, and what it returns is the model's table. -/
theorem prod_tables : ∃ t skew mul16, ProdTables t skew mul16 := by
  obtain ⟨t, h1, h2, h3⟩ := get_exp_log_eq
  obtain ⟨skew, h4, h5, h6⟩ := get_skew_eq t h1
  obtain ⟨mul16, h7, h8⟩ := get_mul16_eq t h1
  refine ⟨t, skew, mul16, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  unfold engine.engine_scalar.Scalar.new
  simp only [h7, h4, bind_ok]

end
end commonware_cryptography.reed_solomon.production
