module

public import CommonwareStorage.Gen.Funs
public import LawfulCheck.Result

/-! # Models of a translated key's chain

Pure Lean descriptions of the chain that `storage/src/index/formal/environment/harness.rs` runs
production's cursor and iterator on, that the proofs in `IndexCursor.lean` and `IndexValues.lean`
describe the code with, and what the operations of the overflow map do on them. Checked; nothing here
is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result LawfulCheck

set_option linter.dupNamespace false

namespace commonware_storage.index.formal
open claims.terms environment.harness

/-- The chain as a list: the inline value, then the overflow values newest first. -/
def orderM (head : Std.U64) (chain : List Std.U64) : List Std.U64 := head :: chain.reverse

@[simp] theorem orderM_length (head : Std.U64) (chain : List Std.U64) :
    (orderM head chain).length = chain.length + 1 := by simp [orderM]

/-- The overflow map of the index. -/
abbrev OMap (S : Type) :=
  std.collections.hash.map.HashMap Std.U64 (alloc.vec.Vec Std.U64) S alloc.alloc.Global

/-- The overflow map in which only `key` has overflow values, `c`, if there are any. -/
def ovm {S : Type} (key : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S) : OMap S :=
  { entries := if c.val = [] then [] else [(key, c)], hasher := h }

/-- The overflow map without overflow values. -/
def ovmNil {S : Type} (h : S) : OMap S := { entries := [], hasher := h }

variable {S H : Type} (BI : core.hash.BuildHasher S H)

theorem ovm_nil {key : Std.U64} {c : alloc.vec.Vec Std.U64} {h : S} (hc : c.val = []) :
    ovm key c h = ovmNil h := by simp [ovm, ovmNil, hc]

theorem vec_nil {c : alloc.vec.Vec Std.U64} (hc : c.val = []) : c = alloc.vec.Vec.new Std.U64 := by
  exact alloc.vec.Vec.ext _ _ (by simpa using hc)

/-- Inserting overflow values that are not empty for the only key. -/
theorem insert_nil (key : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S) (hc : c.val ≠ []) :
    std.collections.hash.map.HashMap.insert core.cmp.EqU64 U64.Insts.CoreHashHash BI
      (ovmNil h) key c = ok (none, ovm key c h) := by
  simp [std.collections.hash.map.HashMap.insert, ovmNil, ovm, hc,
    std.collections.hash.map.HashMap.put]

theorem remove_ovm (key : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S) (hc : c.val ≠ []) :
    std.collections.hash.map.HashMap.remove core.cmp.EqU64 U64.Insts.CoreHashHash BI
      (core.borrow.Borrow.Blanket Std.U64) U64.Insts.CoreHashHash core.cmp.EqU64
      (ovm key c h) key = ok (some c, ovmNil h) := by
  simp [std.collections.hash.map.HashMap.remove, ovmNil, ovm, hc,
    std.collections.hash.map.HashMap.erase, core.borrow.Borrow.Blanket.borrow]

theorem get_ovm (key : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S) :
    std.collections.hash.map.HashMap.get core.cmp.EqU64 U64.Insts.CoreHashHash BI
      (core.borrow.Borrow.Blanket Std.U64) U64.Insts.CoreHashHash core.cmp.EqU64
      (ovm key c h) key = ok (if c.val = [] then none else some c) := by
  by_cases hc : c.val = [] <;>
    simp [std.collections.hash.map.HashMap.get, ovm, hc, std.collections.hash.map.HashMap.find,
      core.borrow.Borrow.Blanket.borrow]

end commonware_storage.index.formal
