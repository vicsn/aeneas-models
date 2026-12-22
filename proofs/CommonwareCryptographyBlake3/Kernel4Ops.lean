import CommonwareCryptographyBlake3.Spec
import LawfulCheck.Result
import Mathlib.Tactic.IntervalCases

/-! # The operations of the scalar backend, lane by lane

What each operation of the scalar SIMD backend on registers of four words returns, as a statement
about each lane. Checked; nothing here is trusted. -/

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Blake3
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3

/-- The rotation of a register rotates each lane. -/
def RotateRight : Prop := ∀ (N : U32) (v : Array U32 4#usize), N.val < 32 →
  ∃ w : Array U32 4#usize, SI.u32x4_rotate_right N () v = ok w ∧
    w.val = v.val.map (fun x => core.num.U32.rotate_right x N)

namespace Kernel4Ops

abbrev Reg := Array U32 4#usize

theorem of_spec {α : Type _} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ v, x = ok v ∧ p v := by
  obtain ⟨v, rfl⟩ := (LawfulCheck.exists_ok_iff_spec x).2 (spec_mono h fun _ _ => trivial)
  exact ⟨v, rfl, (spec_ok v).1 h⟩

theorem index_eq {α : Type _} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, hx, rfl⟩ := of_spec (Array.index_usize_spec v i (by simpa using h))
  rw [hx, getElem!_pos]

theorem update_eq {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update v i x = ok (v.set i x) := by
  obtain ⟨y, hy, rfl⟩ := of_spec (Array.update_spec v i x (by simpa using h))
  exact hy

theorem sindex_eq {α : Type _} [Inhabited α] (v : Slice α) (i : Usize)
    (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, hx, rfl⟩ := of_spec (Slice.index_usize_spec v i (by simpa using h))
  rw [hx, getElem!_pos]

theorem next_some (a b : Usize) (h : a.val < b.val) :
    ∃ a' : Usize, a'.val = a.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
        ok (some a, { start := a', «end» := b }) := by
  obtain ⟨⟨o, r⟩, hx, h1, h2, h3⟩ := of_spec
    (core.iter.range.IteratorRange.next_Usize_some_spec { start := a, «end» := b } h)
  obtain ⟨s, e⟩ := r
  simp only at h1 h2 h3
  subst h1 h3
  exact ⟨s, h2, hx⟩

theorem next_none (a b : Usize) (h : b.val ≤ a.val) :
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
        ok (none, { start := a, «end» := b }) := by
  obtain ⟨⟨o, r⟩, hx, h1, h2⟩ := of_spec
    (core.iter.range.IteratorRange.next_Usize_none_spec { start := a, «end» := b } h)
  subst h1 h2
  exact hx

theorem add (a b : Reg) : ∃ w : Reg, SI.u32x4_add () a b = ok w ∧
    ∀ l < 4, w.val[l]! = core.num.U32.wrapping_add a.val[l]! b.val[l]! := by
  refine of_spec (spec_mono (core.array.from_fn.spec_stateless_getElem! 4#usize _ (a, b)
    (fun l x => x = core.num.U32.wrapping_add a.val[l]! b.val[l]!) ?_) ?_)
  · intro i hi
    simp [commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_add.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_add.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
      index_eq _ i hi, lift]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  · intro w hw l hl
    simpa using hw l hl

theorem xor (a b : Reg) : ∃ w : Reg, SI.u32x4_xor () a b = ok w ∧
    ∀ l < 4, w.val[l]! = a.val[l]! ^^^ b.val[l]! := by
  refine of_spec (spec_mono (core.array.from_fn.spec_stateless_getElem! 4#usize _ (a, b)
    (fun l x => x = a.val[l]! ^^^ b.val[l]!) ?_) ?_)
  · intro i hi
    simp [commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
      index_eq _ i hi, lift]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  · intro w hw l hl
    simpa using hw l hl

theorem rot (hr : RotateRight) (N : U32) (h : N.val < 32) (a : Reg) :
    ∃ w : Reg, SI.u32x4_rotate_right N () a = ok w ∧
      ∀ l < 4, w.val[l]! = core.num.U32.rotate_right a.val[l]! N := by
  obtain ⟨w, hw, hv⟩ := hr N a h
  refine ⟨w, hw, fun l hl => ?_⟩
  have : l < a.val.length := by simpa using hl
  rw [hv, getElem!_pos (a.val.map _) l (by simpa using hl), getElem!_pos a.val l this, List.getElem_map]

/-- Reading a range of an array. -/
theorem aslice {α : Type} {n : Usize} (a : Array α n) (i j : Usize) (h : i.val ≤ j.val)
    (hj : j.val ≤ n.val) : ∃ s : Slice α,
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := i, «end» := j } = ok s ∧
    s.val = (a.val.drop i.val).take (j.val - i.val) := by
  simp only [Array.index_SliceIndexRangeUsizeSlice]
  obtain ⟨s, hs, h1, -⟩ := of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i, «end» := j } a.to_slice (by scalar_tac) (by simp [Array.to_slice]; scalar_tac))
  refine ⟨s, hs, ?_⟩
  rw [h1]
  simp [Array.to_slice, List.slice]

/-- Borrowing a range of an array mutably. -/
theorem amut {α : Type} {n : Usize} (a : Array α n) (i j : Usize) (h : i.val ≤ j.val)
    [Inhabited α] (hj : j.val ≤ n.val) : ∃ (s : Slice α) (back : Slice α → Array α n),
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := i, «end» := j } = ok (s, back) ∧
    s.val.length = j.val - i.val ∧ ∀ s', (back s').val = a.val.setSlice! i.val s'.val := by
  obtain ⟨⟨s, back⟩, hs, -, h2, h3⟩ := of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step a
    { start := i, «end» := j } h hj)
  exact ⟨s, back, hs, h2, h3⟩

theorem to_array {α : Type} (c : core.marker.Copy α)
    (d : core.fmt.Debug core.array.TryFromSliceError) (s : Slice α)
    (h : s.val.length = 4) : ∃ w : Array α 4#usize,
    (do let r ← core.array.TryFromArrayCopySlice.try_from 4#usize c s
        core.result.Result.unwrap d r) = ok w ∧ w.val = s.val := by
  have : s.length = 4#usize := h
  refine ⟨.from s.val (by simpa using h), ?_, by simp⟩
  simp [core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap, h]

theorem load (s : Slice U32) (h : 4 ≤ s.val.length) : ∃ w : Reg, SI.u32x4_load () s = ok w ∧
    w.val = s.val.take 4 := by
  obtain ⟨t, ht, h1, -⟩ := of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 4#usize } s h)
  obtain ⟨w, hw, h2⟩ := to_array core.marker.CopyU32 core.fmt.DebugTryFromSliceError t
    (by rw [h1]; simp [List.slice]; omega)
  refine ⟨w, ?_, by rw [h2, h1]; simp [List.slice]⟩
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load () s = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, ht]
  rw [Aeneas.Std.bind_ok]
  exact hw

/-- The little-endian word at byte `k`. -/
def le4 (l : List U8) (k : Nat) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize [l[k]!, l[k + 1]!, l[k + 2]!, l[k + 3]!])

theorem load_le (s : Slice U8) (h : 16 = s.val.length) :
    ∃ w : Reg, SI.u32x4_load_le () s = ok w ∧ ∀ l < 4, w.val[l]! = le4 s.val (4 * l) := by
  obtain ⟨t, ht, h1, -⟩ := of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 16#usize } s (by simp [← h]))
  have h2 : t = s := by
    apply (Slice.eq_iff _ _).2; rw [h1]; simp [List.slice, h]
  clear h1
  subst h2
  refine of_spec ?_
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le () t ⦃ _ ⦄
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, ht]
  rw [Aeneas.Std.bind_ok]
  refine (spec_mono (core.array.from_fn.spec_stateless_getElem! 4#usize _ t
    (fun l x => x = le4 t.val (4 * l)) ?_) ?_)
  · intro i hi
    have hi : i.val < 4 := hi
    show commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut t i ⦃ _ ⦄
    unfold commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    obtain ⟨a, ha, ha'⟩ := of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    obtain ⟨b, hb, hb'⟩ := of_spec (Usize.add_spec (x := a) (y := 4#usize) (by scalar_tac))
    obtain ⟨u, hu, hu1, -⟩ := of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := a, «end» := b } t (by scalar_tac) (by scalar_tac))
    have hv : u.val = [t.val[4 * i.val]!, t.val[4 * i.val + 1]!, t.val[4 * i.val + 2]!, t.val[4 * i.val + 3]!] := by
      rw [hu1]
      apply List.ext_getElem!
      · simp [List.slice, ← h]; scalar_tac
      · intro n
        have : a.val = 4 * i.val := by scalar_tac
        have : b.val = 4 * i.val + 4 := by scalar_tac
        rcases n with _ | _ | _ | _ | n
        all_goals simp [List.slice, *]
    obtain ⟨w, hw, h2⟩ := to_array core.marker.CopyU8 core.fmt.DebugTryFromSliceError u
      (by rw [hv]; rfl)
    have h3 : w = Array.make 4#usize [t.val[4 * i.val]!, t.val[4 * i.val + 1]!, t.val[4 * i.val + 2]!, t.val[4 * i.val + 3]!] := by
      apply (Array.eq_iff _ _).2; rw [h2, hv]; rfl
    rw [ha, Aeneas.Std.bind_ok, hb, Aeneas.Std.bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst, hu, Aeneas.Std.bind_ok, ← Aeneas.Std.bind_assoc, hw, Aeneas.Std.bind_ok, h3]
    simp [lift, spec_ok, uncurry'_pair, le4]
  · intro w hw l hl
    simpa using hw l hl

theorem store (v : Reg) (s : Slice U32) (h : s.val.length = 4) :
    ∃ s' : Slice U32, SI.u32x4_store () v s = ok s' ∧ s'.val = v.val := by
  show ∃ s' : Slice U32, commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store () v s = ok s' ∧ s'.val = v.val
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store
  obtain ⟨⟨t, back⟩, ht, -, h1, h2⟩ := of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := 4#usize } s (by simp [h]))
  have h3 := of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 t v.to_slice (by
    simpa [Array.to_slice] using h1))
  obtain ⟨u, hu, h4⟩ := h3
  subst h4
  refine ⟨back v.to_slice, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, ht]
    simp [lift, hu]
  · rw [h2]
    apply List.ext_getElem!
    · simp [h]
    · intro n
      simp only [Array.to_slice]
      by_cases hn : n < 4
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp [h, hn])]; simp
      · simp [h, hn]

theorem eta {α : Type} (v : Array α 4#usize) : ∃ a b c d, v = Array.make 4#usize [a, b, c, d] := by
  have h := v.property
  obtain ⟨a, b, c, d, h'⟩ : ∃ a b c d, v.val = [a, b, c, d] := by
    rcases hv : v.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all
  exact ⟨a, b, c, d, (Array.eq_iff _ _).2 (by simpa using h')⟩

theorem ix4 {α : Type} (a b c d : α) :
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 0#usize = ok a ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 1#usize = ok b ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 2#usize = ok c ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 3#usize = ok d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem zip_lo (a b c d e f g h : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_lo () (Array.make 4#usize [a, b, c, d]) (Array.make 4#usize [e, f, g, h]) =
      ok (Array.make 4#usize [a, e, b, f]) := by
  simp only [commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_lo, ix4, Aeneas.Std.bind_ok]

theorem zip_hi (a b c d e f g h : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_hi () (Array.make 4#usize [a, b, c, d]) (Array.make 4#usize [e, f, g, h]) =
      ok (Array.make 4#usize [c, g, d, h]) := by
  simp only [commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_hi, ix4, Aeneas.Std.bind_ok]

theorem zip64_lo (a b c d e f g h : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_lo () (Array.make 4#usize [a, b, c, d]) (Array.make 4#usize [e, f, g, h]) =
      ok (Array.make 4#usize [a, b, e, f]) := by
  simp only [commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_lo, ix4, Aeneas.Std.bind_ok]

theorem zip64_hi (a b c d e f g h : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_hi () (Array.make 4#usize [a, b, c, d]) (Array.make 4#usize [e, f, g, h]) =
      ok (Array.make 4#usize [c, d, g, h]) := by
  simp only [commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_hi, ix4, Aeneas.Std.bind_ok]

theorem transpose (R : Array Reg 4#usize) : ∃ T : Array Reg 4#usize,
    simd.transpose_4x4 SI () R = ok T ∧
    ∀ r < 4, ∀ l < 4, T.val[r]!.val[l]! = R.val[l]!.val[r]! := by
  obtain ⟨a, b, c, d, rfl⟩ := eta R
  obtain ⟨a0, a1, a2, a3, rfl⟩ := eta a
  obtain ⟨b0, b1, b2, b3, rfl⟩ := eta b
  obtain ⟨c0, c1, c2, c3, rfl⟩ := eta c
  obtain ⟨d0, d1, d2, d3, rfl⟩ := eta d
  refine ⟨Array.make 4#usize [Array.make 4#usize [a0, b0, c0, d0], Array.make 4#usize [a1, b1, c1, d1],
    Array.make 4#usize [a2, b2, c2, d2], Array.make 4#usize [a3, b3, c3, d3]], ?_, ?_⟩
  · simp only [simd.transpose_4x4, ix4, zip_lo, zip_hi, zip64_lo, zip64_hi, Aeneas.Std.bind_ok]
  intro r hr l hl
  interval_cases r <;> interval_cases l <;> rfl

end Kernel4Ops
end Blake3
