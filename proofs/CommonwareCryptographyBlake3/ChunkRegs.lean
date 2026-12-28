import CommonwareCryptographyBlake3.ChunkFold

/-! # Registers of the scalar backend

What production loads into registers of four words for one compression, and one compression over
them, as equations. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkRegs
open ChunkFold

@[inherit_doc] scoped notation "load32" => commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load
@[inherit_doc] scoped notation "loadLe" => commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le
@[inherit_doc] scoped notation "storeLe" => commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store_le

/-- The first and the last four words of a chaining value. -/
def lo (k : Key) : Array U32 4#usize := .from (k.val.take 4) (by simp)
def hi (k : Key) : Array U32 4#usize := .from (k.val.drop 4) (by simp)

@[simp] theorem lo_val (k : Key) : (lo k).val = k.val.take 4 := by simp [lo]
@[simp] theorem hi_val (k : Key) : (hi k).val = k.val.drop 4 := by simp [hi]

theorem array_ext {α : Type} {n : Usize} {a b : Array α n} (h : a.val = b.val) : a = b := by
  simpa [Array.eq_iff] using h

theorem load_ok (s : Slice U32) (v : Array U32 4#usize) (h : v.val = s.val) :
    load32 () s = ok v := by
  apply eq_ok
  have hl : s.val.length = 4 := by rw [← h]; simp
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load
  step as ⟨s1, hs1⟩
  step as ⟨r, hr⟩
  have hs : s1.val = s.val := by simp [hs1, List.slice, hl]
  cases r with
  | Ok a =>
    simp only [core.result.Result.unwrap, WP.spec_ok]
    exact array_ext (by rw [h, ← hs]; exact hr.1)
  | Err e => exact absurd (by simp [Slice.length, hs, hl]) hr

theorem load_make (l : List U32) (h : l.length = 4) :
    load32 () (Array.to_slice (Array.make 4#usize l h)) = ok (Array.make 4#usize l h) :=
  load_ok _ _ (by simp)

theorem load_lo {β : Type} (k : Key) (f : Array U32 4#usize → Result β) :
    Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := 0#usize, «end» := 4#usize })
      (fun s => Std.bind (load32 () s) f) = f (lo k) := by
  have h : WP.spec (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := 0#usize, «end» := 4#usize })
      fun s => s.val = (lo k).val := by
    step as ⟨s, hs⟩
    simp [hs, List.slice]
  obtain ⟨s, h1, h2⟩ := exists_ok h
  rw [h1, Std.bind_ok, load_ok s _ h2.symm, Std.bind_ok]

theorem load_hi {β : Type} (k : Key) (f : Array U32 4#usize → Result β) :
    Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := 4#usize, «end» := 8#usize })
      (fun s => Std.bind (load32 () s) f) = f (hi k) := by
  have h : WP.spec (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := 4#usize, «end» := 8#usize })
      fun s => s.val = (hi k).val := by
    step as ⟨s, hs⟩
    simp [hs, List.slice]
  obtain ⟨s, h1, h2⟩ := exists_ok h
  rw [h1, Std.bind_ok, load_ok s _ h2.symm, Std.bind_ok]

/-- Writing the two halves of a list. -/
theorem setSlice_halves {α : Type} (n : Nat) (z a b : List α) (hz : z.length = n + n) (ha : a.length = n)
    (hb : b.length = n) : (z.setSlice! 0 a).setSlice! n b = a ++ b := by
  have h1 : z.setSlice! 0 a = a ++ z.drop n := by
    simp [List.setSlice!, hz, ha, List.take_of_length_le]
  rw [h1]
  simp only [List.setSlice!, List.length_append, List.length_drop, hz, ha, hb]
  rw [show min n (n + (n + n - n) - n) = n by omega, List.take_left' ha,
    List.take_of_length_le (l := b) (by omega), List.drop_of_length_le (by simp; omega), List.append_nil]

/-- The register that sixteen bytes load into. -/
noncomputable def ld (l : List U8) : Array U32 4#usize := valOf (loadLe () (sl l))

theorem load_le_ok (s : Slice U8) (h : s.val.length = 16) :
    loadLe () s = ok (ld s.val) := by
  have : ∃ v, loadLe () s = ok v := by
    rw [LawfulCheck.exists_ok_iff_spec]
    unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le
    step as ⟨s1, hs1⟩
    have hl : s1.val.length = 16 := by simp [hs1, List.slice, h]
    refine WP.spec_mono (core.array.from_fn.spec_stateless_getElem! _ _ _ (fun _ _ => True) ?_) fun _ _ => trivial
    intro i hi
    show WP.spec (commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut s1 i) _
    unfold commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    have hi4 : i.val < 4 := by simpa using hi
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨s2, hs2, hl2⟩
    step as ⟨r, hr⟩
    cases r with
    | Ok a => simp [core.result.Result.unwrap, lift]
    | Err e => exact absurd (by rw [hl2]; scalar_tac) hr
  rw [eq_ok_valOf this, ld, sl_of_slice]

theorem load_arr {β : Type} (b : Array U8 64#usize) (i j : Usize) (hij : j.val = i.val + 16)
    (hj : j.val ≤ 64) (f : Array U32 4#usize → Result β) :
    Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j })
      (fun s => Std.bind (loadLe () s) f) = f (ld (b.val.slice i.val j.val)) := by
  have h : WP.spec (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j })
      fun s => s.val = b.val.slice i.val j.val ∧ s.val.length = 16 := by
    step as ⟨s, hs, hl⟩
    simp only [Slice.length] at hl
    exact ⟨by simpa using hs, by omega⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_ok h
  rw [h1, Std.bind_ok, load_le_ok s h3, Std.bind_ok, h2]

theorem load_slice {β : Type} (b : Slice U8) (i j : Usize) (hij : j.val = i.val + 16)
    (hj : j.val ≤ b.val.length) (f : Array U32 4#usize → Result β) :
    Std.bind (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := i, «end» := j })
      (fun s => Std.bind (loadLe () s) f) = f (ld (b.val.slice i.val j.val)) := by
  have h : WP.spec (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := i, «end» := j })
      fun s => s.val = b.val.slice i.val j.val ∧ s.val.length = 16 := by
    step as ⟨s, hs, hl⟩
    simp only [Slice.length] at hl
    exact ⟨hs, by omega⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_ok h
  rw [h1, Std.bind_ok, load_le_ok s h3, Std.bind_ok, h2]

theorem start_eq : compress.CHUNK_START = ok 1#u32 := by
  apply eq_ok; unfold compress.CHUNK_START; step*
theorem end_eq : compress.CHUNK_END = ok 2#u32 := by
  apply eq_ok; unfold compress.CHUNK_END; step*
theorem parent_eq : compress.PARENT = ok 4#u32 := by
  apply eq_ok; unfold compress.PARENT; step*
theorem root_eq : compress.ROOT = ok 8#u32 := by
  apply eq_ok; unfold compress.ROOT; step*

theorem IV_eq : compress.IV = lawful.environment.model.IV := by
  simp only [global_simps]

theorem or_zero (x : U32) : x ||| 0#u32 = x := by
  apply UScalar.eq_of_val_eq; simp

theorem zero_or (x : U32) : 0#u32 ||| x = x := by
  apply UScalar.eq_of_val_eq; simp

theorem or3 (x y z : U32) : x ||| y ||| z = x ||| (y ||| z) := by
  apply UScalar.eq_of_val_eq; simp [Nat.or_assoc]

/-- The high word of a counter. -/
noncomputable def ctrHi (ctr : U64) : U64 := valOf (ctr >>> 32#i32)
theorem shr_eq (ctr : U64) : (ctr >>> 32#i32 : Result U64) = ok (ctrHi ctr) := by
  apply eq_ok_valOf
  rw [LawfulCheck.exists_ok_iff_spec]
  step*

end ChunkRegs
end Blake3
