import CommonwareCryptographyBlake3.CompressWords

/-! # The bytes that production makes of words

`le_bytes_from_words_32` and the store of four words, which copy the bytes of one word at a time
into a range of the output. Together with `CompressWords.lean` this gives `BytesSpec`.
Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

namespace Blake3
namespace CompressBytes
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3 commonware_cryptography_blake3.formal.environment
open CompressRounds CompressWords

theorem ts {α : Type} {n : Usize} (a : Array α n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

theorem copy_ok (s t : Slice U8) (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok t :=
  LawfulCheck.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s t h)

theorem bytes_prod_loop (words : Slice U32) (hw : words.val.length = 8) (n : Nat) :
    ∀ (b : Cv) (i : Usize), i.val + n = 8 →
    b.val = wordsBytes (words.val.take i.val) ++ List.replicate (32 - 4 * i.val) 0#u8 →
    ∃ r : Cv, compress.le_bytes_from_words_32_loop ⟨⟨words, i.val⟩, i⟩ b = ok r ∧
      r.val = wordsBytes words.val := by
  induction n with
  | zero =>
    intro b i hi hb
    refine ⟨b, ?_, ?_⟩
    · rw [compress.le_bytes_from_words_32_loop.eq_1]
      have h : ¬ i.val < words.len.val := by simp; omega
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, h, _root_.dite_false, bind_ok, uncurry_apply_pair]
    · rw [hb, show i.val = 8 by omega, List.take_of_length_le (by omega)]
      simp
  | succ n ih =>
    intro b i hi hb
    have hl : i.val < words.val.length := by omega
    have h : i.val < words.len.val := by simpa using hl
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨a0, e0, h0⟩ := of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    obtain ⟨a1, e1, h1⟩ := of_spec (Usize.add_spec (x := a0) (y := 4#usize) (by scalar_tac))
    have h0 : a0.val = 4 * i.val := h0
    have h1 : a1.val = a0.val + 4 := h1
    have hj' : j.val = i.val + 1 := hj'
    obtain ⟨t, back, ht, hlen, hback⟩ := amut b a0 a1 (by omega) (show a1.val ≤ 32 by omega)
    obtain ⟨w, hw'⟩ : ∃ w, w = core.num.U32.to_le_bytes words.val[i.val] := ⟨_, rfl⟩
    have hwl : w.val.length = 4 := hw' ▸ to_le_length _
    obtain ⟨r, hr, hr'⟩ := ih (back w.to_slice) j (by omega) (by
      rw [hback, hb, ts,
        setSlice_append _ _ _ _ (by rw [wordsBytes_length, List.length_take]; omega)
          (by rw [List.length_replicate]; omega), hj', take_words _ _ hl, List.drop_replicate, hwl, hw',
        show 32 - 4 * i.val - 4 = 32 - 4 * (i.val + 1) by omega]
      rfl)
    refine ⟨r, ?_, hr'⟩
    rw [compress.le_bytes_from_words_32_loop.eq_1]
    have hc : core.slice.Slice.copy_from_slice core.marker.CopyU8 t w.to_slice = ok w.to_slice :=
      copy_ok _ _ (by rw [hlen, ts, hwl]; omega)
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, h, _root_.dite_true, bind_ok, hj, e0, e1, ht, lift,
      uncurry_apply_pair]
    subst hw'
    refine (congrArg (fun x => Std.bind x _) hc).trans ((bind_ok _ _).trans ?_)
    rw [← hj']
    exact hr

theorem bytes_prod (cv : Key) : ∃ r : Cv, compress.le_bytes_from_words_32 cv = ok r ∧
    r.val = wordsBytes cv.val := by
  unfold compress.le_bytes_from_words_32
  obtain ⟨r, h, hr⟩ := bytes_prod_loop cv.to_slice (by rw [ts]; simp) 8 (Array.repeat 32#usize 0#u8)
    0#usize rfl (by simp [Array.repeat, wordsBytes])
  refine ⟨r, ?_, by rw [hr, ts]⟩
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact h

/-- Writing the bytes of one word into a range of a slice. -/
theorem store_word (s : Slice U8) (i j : Usize) (hij : j.val = i.val + 4) (hj : j.val ≤ s.val.length)
    (p z : List U8) (hs : s.val = p ++ z) (hp : i.val = p.length) (w : U32) :
    ∃ (t : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := i, «end» := j } = ok (t, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 t (core.num.U32.to_le_bytes w).to_slice =
        ok (core.num.U32.to_le_bytes w).to_slice ∧
      (back (core.num.U32.to_le_bytes w).to_slice).val =
        (p ++ (core.num.U32.to_le_bytes w).val) ++ z.drop 4 := by
  obtain ⟨⟨t, back⟩, ht, -, h1, h2⟩ := of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := i, «end» := j } s (show i.val ≤ j.val by omega) hj)
  have hl := to_le_length w
  refine ⟨t, back, ht, copy_ok _ _ ?_, ?_⟩
  · rw [ts, hl]
    have : t.val.length = j.val - i.val := h1
    omega
  · have hz : p.length + z.length = s.val.length := by rw [hs, List.length_append]
    rw [h2, Slice.setSlice!_val, hs,
      ts,
      setSlice_append _ _ _ _ hp (by omega), hl]

theorem index_to (s : Slice U8) (h : 4 ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } =
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 0#usize, «end» := 4#usize } := by
  show core.slice.index.SliceIndexRangeToUsizeSlice.index_mut _ _ =
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _
  have h' : (4#usize).val ≤ s.length := h
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut]

theorem store (w : Reg) (s : Slice U8) (h : s.val.length = 16) :
    ∃ s' : Slice U8, SI.u32x4_store_le () w s = ok s' ∧ s'.val = wordsBytes w.val := by
  obtain ⟨a, b, c, d, rfl⟩ := eta4 w
  obtain ⟨t0, k0, e0, c0, v0⟩ := store_word s 0#usize 4#usize rfl (by rw [h]; decide) [] s.val rfl rfl a
  have l0 := to_le_length a; have l1 := to_le_length b; have l2 := to_le_length c
  have l3 := to_le_length d
  obtain ⟨t1, k1, e1, c1, v1⟩ := store_word _ 4#usize 8#usize rfl
    (by rw [v0]; simp only [List.length_append, List.length_drop, List.length_nil, l0, h]; decide)
    _ _ v0 (by simp only [List.length_append, List.length_nil, l0]; rfl) b
  obtain ⟨t2, k2, e2, c2, v2⟩ := store_word _ 8#usize 12#usize rfl
    (by rw [v1]; simp only [List.length_append, List.length_drop, List.length_nil, l0, l1, h]; decide)
    _ _ v1 (by simp only [List.length_append, List.length_nil, l0, l1]; rfl) c
  obtain ⟨t3, k3, e3, c3, v3⟩ := store_word _ 12#usize 16#usize rfl
    (by rw [v2]; simp only [List.length_append, List.length_drop, List.length_nil, l0, l1, l2, h]; decide)
    _ _ v2 (by simp only [List.length_append, List.length_nil, l0, l1, l2]; rfl) d
  refine ⟨_, ?_, v3.trans ?_⟩
  · show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store_le () _ s = _
    unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store_le
    rw [index_to s (by omega)]
    simp only [ix4, lift, bind_ok, e0, c0, e1, c1, e2, c2, e3, c3, uncurry_apply_pair]
  · rw [List.drop_of_length_le (by simp only [List.length_drop, h]; decide)]
    simp [wordsBytes]

theorem key_words (k : Cv) : ∃ w, compress.words_from_le_bytes_32 k = ok w ∧
    model.key_words k = ok w := by
  refine ⟨_, words_prod32 k, ?_⟩
  have hk : k.val.length = 32 := by simp
  unfold model.key_words
  simp only [lift, bind_ok]
  rw [words_model _ (by rw [ts, hk]; decide), bind_ok, W]
  simp only [ix16, bind_ok, ts]
  have e : ∀ i, i < 29 → le4 (k.val ++ List.replicate (64 - k.val.length) 0#u8) i = le4 k.val i := by
    intro i hi
    have g : ∀ j, j < 32 → (k.val ++ List.replicate (64 - k.val.length) 0#u8)[j]! = k.val[j]! := by
      intro j hj
      rw [getElem!_pos _ j (by rw [List.length_append]; omega), getElem!_pos k.val j (by omega),
        List.getElem_append_left]
    simp only [le4, g i (by omega), g (i + 1) (by omega), g (i + 2) (by omega), g (i + 3) (by omega)]
  simp (discharger := decide) only [e]

end CompressBytes

open CompressBytes CompressWords Aeneas.Std in
theorem bytesSpec : BytesSpec := by
  have hb : ∀ cv : Key, bytesV cv = (bytes_model cv).choose := fun cv => by
    exact (congrArg valOf (bytes_model cv).choose_spec.1).trans (valOf_ok _)
  have hv : ∀ cv : Key, (bytesV cv).val = wordsBytes cv.val := fun cv => by
    rw [hb]; exact (bytes_model cv).choose_spec.2
  refine ⟨fun cv => ?_, hv, fun cv => ?_, key_words, store⟩
  · rw [hb]; exact (bytes_model cv).choose_spec.1
  · obtain ⟨r, h, hr⟩ := bytes_prod cv
    rw [h, Aeneas.Std.Array.ext _ _ (hr.trans (hv cv).symm)]

end Blake3
