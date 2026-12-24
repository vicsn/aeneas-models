import CommonwareCryptographyBlake3.Spec

/-! # The core functions that the scalar backend calls

Rotations, shuffles, blends and alignments of the scalar backend call `[T; N]::map`,
`Range::contains` and `RangeInclusive::contains`. `Externals` states what they return at the types
where they are used, and `externals` proves it from their models in Aeneas's library.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

/-- What `map` on arrays, and `contains` on half-open and on closed ranges, return. -/
structure Externals : Prop where
  /-- A closure that keeps its state maps each element. -/
  map : ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U) (a : Array T N) (f : F)
    (g : T → U), (∀ x, inst.call_mut f x = ok (g x, f)) →
    core.array.Array.map inst a f = ok (Array.from (a.val.map g) (by simp))
  contains : ∀ (r : core.ops.range.Range I32) (x : I32),
    core.ops.range.Range.contains core.cmp.PartialOrdI32 core.cmp.PartialOrdI32
      core.cmp.PartialOrdI32 r x = ok (decide (r.start.val ≤ x.val ∧ x.val < r.end.val))
  containsIncl : ∀ (lo hi x : I32),
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI32 core.cmp.PartialOrdI32
      core.cmp.PartialOrdI32 ⟨lo, hi, false⟩ x = ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val))

theorem map_loop {T F U : Type} (inst : core.ops.function.FnMut F T U) (f : F) (g : T → U)
    (h : ∀ x, inst.call_mut f x = ok (g x, f)) (l : List T) :
    core.array.Array.map.loop inst l f = ok ⟨l.map g, by simp⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [core.array.Array.map.loop, h, ih]

theorem externals : Externals where
  map inst a f g h := by
    unfold core.array.Array.map
    simp [map_loop inst f g h]
  contains r x := by
    by_cases h1 : r.start.val ≤ x.val <;> by_cases h2 : x.val < r.end.val <;>
      simp [core.ops.range.Range.contains, core.cmp.impls.PartialOrdI32.le,
        core.cmp.impls.PartialOrdI32.lt, h1, h2]
  containsIncl lo hi x := by
    by_cases h1 : lo.val ≤ x.val <;> by_cases h2 : x.val ≤ hi.val <;>
      simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdI32.le, h1, h2]

end Blake3
