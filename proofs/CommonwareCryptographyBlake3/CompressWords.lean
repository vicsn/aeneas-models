import CommonwareCryptographyBlake3.CompressRounds

/-! # Words and bytes of blocks and chaining values

The words of a block, the permutation of the message, and the bytes of a chaining value, as the model
and production compute them, and the loads and the store of the scalar backend.
Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

namespace Blake3.CompressWords
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3 commonware_cryptography_blake3.formal.environment
open CompressRounds

abbrev Reg := Array U32 4#usize

theorem of_spec {α : Type _} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ v, x = ok v ∧ p v := by
  obtain ⟨v, rfl⟩ := (LawfulCheck.exists_ok_iff_spec x).2 (spec_mono h fun _ _ => trivial)
  exact ⟨v, rfl, (spec_ok v).1 h⟩

theorem index_ok {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize v i = ok v.val[i.val]! := by
  apply LawfulCheck.ok_of_spec
  refine spec_mono (Array.index_usize_spec v i (by simpa using h)) fun x hx => ?_
  rw [hx, getElem!_pos v.val i.val (by simpa using h)]

theorem update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update v i x = ok (v.set i x) :=
  LawfulCheck.ok_of_spec (Array.update_spec v i x (by simpa using h))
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

theorem set16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : U32) :
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 0#usize x =
      mk16 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 1#usize x =
      mk16 a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 2#usize x =
      mk16 a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 3#usize x =
      mk16 a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 4#usize x =
      mk16 a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 5#usize x =
      mk16 a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 6#usize x =
      mk16 a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 7#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 8#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 9#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 10#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 11#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 12#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 13#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 14#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15 ∧
    (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15).set 15#usize x =
      mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem repeat16 : Array.repeat 16#usize 0#u32 =
    mk16 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 0#u32 := rfl

/-! ## The words of a block -/

/-- The sixteen words of 64 bytes. -/
def W (l : List U8) : Array U32 16#usize :=
  mk16 (le4 l 0) (le4 l 4) (le4 l 8) (le4 l 12) (le4 l 16) (le4 l 20) (le4 l 24) (le4 l 28) (le4 l 32) (le4 l 36) (le4 l 40) (le4 l 44) (le4 l 48) (le4 l 52) (le4 l 56) (le4 l 60)

theorem words_prod (b : Array U8 64#usize) : compress.words_from_le_bytes_64 b = ok (W b.val) := by
  unfold compress.words_from_le_bytes_64
  simp (discharger := decide) only [index_ok, lift, bind_ok]
  rfl

theorem words_prod32 (b : Array U8 32#usize) : compress.words_from_le_bytes_32 b =
    ok (mk8 (le4 b.val 0) (le4 b.val 4) (le4 b.val 8) (le4 b.val 12) (le4 b.val 16) (le4 b.val 20) (le4 b.val 24) (le4 b.val 28)) := by
  unfold compress.words_from_le_bytes_32
  simp (discharger := decide) only [index_ok, lift, bind_ok]
  rfl

theorem words_loop0 (s : Slice U8) (hs : s.val.length ≤ 64) (n : Nat) :
    ∀ (b : Array U8 64#usize) (i : Usize), i.val + n = s.val.length →
      b.val = s.val.take i.val ++ List.replicate (64 - i.val) 0#u8 →
      ∃ r : Array U8 64#usize, model.words_loop0 s b i = ok r ∧
        r.val = s.val ++ List.replicate (64 - s.val.length) 0#u8 := by
  induction n with
  | zero =>
    intro b i hi hb
    have h : ¬ i < Slice.len s := by scalar_tac
    refine ⟨b, ?_, ?_⟩
    · rw [model.words_loop0.eq_1]
      simp only [h, ite_false]
    · rw [hb, show i.val = s.val.length by omega, List.take_length]
  | succ n ih =>
    intro b i hi hb
    have h : i < Slice.len s := by scalar_tac
    have hl : i.val < s.val.length := by omega
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hx : Slice.index_usize s i = ok s.val[i.val] :=
      LawfulCheck.ok_of_spec (Slice.index_usize_spec s i (by simpa using hl))
    obtain ⟨r, hr, hr'⟩ := ih (b.set i s.val[i.val]) j (by scalar_tac) (by
      have e : j.val = i.val + 1 := by scalar_tac
      rw [Array.set_val_eq, hb, e, show 64 - i.val = (64 - (i.val + 1)) + 1 by omega,
        List.replicate_succ, List.take_add_one, List.getElem?_eq_getElem hl]
      rw [List.set_append_right _ _ (by simp)]
      simp only [List.length_take, Nat.min_eq_left hl.le, Nat.sub_self, List.set_cons_zero,
        Option.toList, List.append_assoc, List.singleton_append])
    refine ⟨r, ?_, hr'⟩
    rw [model.words_loop0.eq_1]
    simp only [h, ite_true, hx, bind_ok, update_ok b i _ (show i.val < 64 by omega), hj]
    exact hr

theorem words_step (b : Array U8 64#usize) (w : Array U32 16#usize) (i i4 j : Usize)
    (hi : i.val < 16) (h4 : 4 * i.val = i4.val) (hj : i.val + 1 = j.val) :
    model.words_loop1 b w i = model.words_loop1 b (w.set i (le4 b.val i4.val)) j := by
  rw [model.words_loop1.eq_1]
  have h : i < 16#usize := by scalar_tac
  obtain ⟨a1, e1, h1⟩ := of_spec (Usize.add_spec (x := i4) (y := 1#usize) (by scalar_tac))
  obtain ⟨a2, e2, h2⟩ := of_spec (Usize.add_spec (x := i4) (y := 2#usize) (by scalar_tac))
  obtain ⟨a3, e3, h3⟩ := of_spec (Usize.add_spec (x := i4) (y := 3#usize) (by scalar_tac))
  simp only [h, ite_true, mul_ok 4#usize i i4 h4, bind_ok, e1, e2, e3,
    index_ok b i4 (show i4.val < 64 by omega), index_ok b a1 (show a1.val < 64 by scalar_tac),
    index_ok b a2 (show a2.val < 64 by scalar_tac), index_ok b a3 (show a3.val < 64 by scalar_tac),
    lift, update_ok w i _ hi, add_ok i 1#usize j hj, h1, h2, h3]
  rfl

theorem words_loop1 (b : Array U8 64#usize) :
    model.words_loop1 b (Array.repeat 16#usize 0#u32) 0#usize = ok (W b.val) := by
  rw [words_step b _ 0#usize 0#usize 1#usize (by decide) rfl rfl]
  rw [words_step b _ 1#usize 4#usize 2#usize (by decide) rfl rfl]
  rw [words_step b _ 2#usize 8#usize 3#usize (by decide) rfl rfl]
  rw [words_step b _ 3#usize 12#usize 4#usize (by decide) rfl rfl]
  rw [words_step b _ 4#usize 16#usize 5#usize (by decide) rfl rfl]
  rw [words_step b _ 5#usize 20#usize 6#usize (by decide) rfl rfl]
  rw [words_step b _ 6#usize 24#usize 7#usize (by decide) rfl rfl]
  rw [words_step b _ 7#usize 28#usize 8#usize (by decide) rfl rfl]
  rw [words_step b _ 8#usize 32#usize 9#usize (by decide) rfl rfl]
  rw [words_step b _ 9#usize 36#usize 10#usize (by decide) rfl rfl]
  rw [words_step b _ 10#usize 40#usize 11#usize (by decide) rfl rfl]
  rw [words_step b _ 11#usize 44#usize 12#usize (by decide) rfl rfl]
  rw [words_step b _ 12#usize 48#usize 13#usize (by decide) rfl rfl]
  rw [words_step b _ 13#usize 52#usize 14#usize (by decide) rfl rfl]
  rw [words_step b _ 14#usize 56#usize 15#usize (by decide) rfl rfl]
  rw [words_step b _ 15#usize 60#usize 16#usize (by decide) rfl rfl]
  rw [model.words_loop1.eq_1]
  simp only [show ¬ (16#usize : Usize) < 16#usize by decide, ite_false, repeat16, set16]
  rfl

theorem words_model (s : Slice U8) (hs : s.val.length ≤ 64) :
    model.words s = ok (W (s.val ++ List.replicate (64 - s.val.length) 0#u8)) := by
  unfold model.words
  obtain ⟨r, hr, hr'⟩ := words_loop0 s hs s.val.length (Array.repeat 64#usize 0#u8) 0#usize
    (by simp) (by simp [Array.repeat])
  simp only [hr, bind_ok]
  rw [words_loop1, hr']

/-! ## The permutation of the message -/

theorem permute_step (m w : Array U32 16#usize) (i p j : Usize) (hi : i.val < 16)
    (hp : model.PERMUTATION.val[i.val]! = p) (hp' : p.val < 16) (hj : i.val + 1 = j.val) :
    model.permute_loop m w i = model.permute_loop m (w.set i (el m p.val)) j := by
  rw [model.permute_loop.eq_1]
  have h : i < 16#usize := by scalar_tac
  simp only [h, ite_true, index_ok model.PERMUTATION i hi, hp, index_ok m p hp', bind_ok,
    update_ok w i _ hi, add_ok i 1#usize j hj]

theorem permute_model (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    model.permute (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
      ok (mk16 m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) := by
  unfold model.permute
  rw [permute_step _ _ 0#usize 2#usize 1#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 1#usize 6#usize 2#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 2#usize 3#usize 3#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 3#usize 10#usize 4#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 4#usize 7#usize 5#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 5#usize 0#usize 6#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 6#usize 4#usize 7#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 7#usize 13#usize 8#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 8#usize 1#usize 9#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 9#usize 11#usize 10#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 10#usize 12#usize 11#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 11#usize 5#usize 12#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 12#usize 9#usize 13#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 13#usize 14#usize 14#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 14#usize 15#usize 15#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [permute_step _ _ 15#usize 8#usize 16#usize (by decide) (by unfold model.PERMUTATION; rfl) (by decide) rfl]
  rw [model.permute_loop.eq_1]
  simp only [show ¬ (16#usize : Usize) < 16#usize by decide, ite_false, repeat16, set16]
  rfl

/-! ## The bytes of words -/

theorem setSlice_append {α : Type} (p z q : List α) (i : Nat) (hi : i = p.length)
    (h : q.length ≤ z.length) : (p ++ z).setSlice! i q = p ++ q ++ z.drop q.length := by
  subst hi
  simp [List.setSlice!, List.take_of_length_le, h, List.drop_append]

theorem to_le_length (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := by simp

theorem to_le_eta (w : U32) : let l := (core.num.U32.to_le_bytes w).val
    l = [l[0]!, l[1]!, l[2]!, l[3]!] := by
  obtain ⟨a, b, c, d, h⟩ := eta4 (core.num.U32.to_le_bytes w)
  rw [h]; rfl

theorem set4 (p z : List U8) (i : Nat) (hi : i = p.length) (w : List U8)
    (hz : 4 ≤ z.length) (hw' : w = [w[0]!, w[1]!, w[2]!, w[3]!]) :
    ((((p ++ z).set i w[0]!).set (i + 1) w[1]!).set (i + 2) w[2]!).set (i + 3) w[3]! =
      p ++ w ++ z.drop 4 := by
  subst hi
  match z, hz with
  | a :: b :: c :: d :: z, _ =>
    conv => rhs; rw [hw']
    simp [List.set_append]

theorem take_words (l : List U32) (i : Nat) (h : i < l.length) : wordsBytes (l.take (i + 1)) =
    wordsBytes (l.take i) ++ (core.num.U32.to_le_bytes l[i]).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [wordsBytes, List.flatMap_append, Option.toList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem wordsBytes_length (l : List U32) : (wordsBytes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := to_le_length a
    simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem bytes_model_loop (cv : Key) (n : Nat) : ∀ (b : Cv) (i : Usize), i.val + n = 8 →
    b.val = wordsBytes (cv.val.take i.val) ++ List.replicate (32 - 4 * i.val) 0#u8 →
    ∃ r : Cv, model.cv_bytes_loop cv b i = ok r ∧ r.val = wordsBytes cv.val := by
  have hcv : cv.val.length = 8 := by simp
  induction n with
  | zero =>
    intro b i hi hb
    have h : ¬ i < 8#usize := by scalar_tac
    refine ⟨b, ?_, ?_⟩
    · rw [model.cv_bytes_loop.eq_1]
      simp only [h, ite_false]
    · rw [hb, show i.val = 8 by omega, List.take_of_length_le (by omega)]
      simp
  | succ n ih =>
    intro b i hi hb
    have h : i < 8#usize := by scalar_tac
    have hl : i.val < cv.val.length := by omega
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨a0, e0, h0⟩ := of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    obtain ⟨a1, e1, h1⟩ := of_spec (Usize.add_spec (x := a0) (y := 1#usize) (by scalar_tac))
    obtain ⟨a2, e2, h2⟩ := of_spec (Usize.add_spec (x := a0) (y := 2#usize) (by scalar_tac))
    obtain ⟨a3, e3, h3⟩ := of_spec (Usize.add_spec (x := a0) (y := 3#usize) (by scalar_tac))
    have h0 : a0.val = 4 * i.val := h0
    have h1 : a1.val = a0.val + 1 := h1
    have h2 : a2.val = a0.val + 2 := h2
    have h3 : a3.val = a0.val + 3 := h3
    have hj' : j.val = i.val + 1 := hj'
    let w := core.num.U32.to_le_bytes cv.val[i.val]!
    obtain ⟨r, hr, hr'⟩ := ih ((((b.set a0 w.val[0]!).set a1 w.val[1]!).set a2 w.val[2]!).set a3
        w.val[3]!) j (by omega) (by
      simp only [Array.set_val_eq, h1, h2, h3]
      rw [hb, set4 _ _ _ (by rw [wordsBytes_length, List.length_take]; omega) w.val
        (by rw [List.length_replicate]; omega) (to_le_eta _), hj', take_words _ _ hl,
        List.drop_replicate]
      simp only [w]
      rw [getElem!_pos cv.val i.val hl, show 32 - 4 * i.val - 4 = 32 - 4 * (i.val + 1) by omega])
    refine ⟨r, ?_, hr'⟩
    rw [model.cv_bytes_loop.eq_1]
    simp only [h, ite_true, index_ok cv i (show i.val < 8 by omega), lift, bind_ok, e0, e1, e2, e3,
      index_ok (core.num.U32.to_le_bytes _) 0#usize (by decide),
      index_ok (core.num.U32.to_le_bytes _) 1#usize (by decide),
      index_ok (core.num.U32.to_le_bytes _) 2#usize (by decide),
      index_ok (core.num.U32.to_le_bytes _) 3#usize (by decide),
      update_ok (n := 32#usize) _ a0 _ (show a0.val < 32 by omega), update_ok (n := 32#usize) _ a1 _ (show a1.val < 32 by omega),
      update_ok (n := 32#usize) _ a2 _ (show a2.val < 32 by omega), update_ok (n := 32#usize) _ a3 _ (show a3.val < 32 by omega), hj]
    exact hr

theorem bytes_model (cv : Key) : ∃ r : Cv, model.cv_bytes cv = ok r ∧ r.val = wordsBytes cv.val := by
  unfold model.cv_bytes
  exact bytes_model_loop cv 8 _ 0#usize rfl (by simp [Array.repeat, wordsBytes])

end Blake3.CompressWords
