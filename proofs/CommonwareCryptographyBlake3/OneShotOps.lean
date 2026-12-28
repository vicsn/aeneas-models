import CommonwareCryptographyBlake3.Tree
import CommonwareCryptographyBlake3.Stack

/-! # Operations of the one-shot hasher

Equations for the slice, block, key and flag operations that the loops of the one-shot hasher share,
and what the scalar kernels that hash a row of chunks or parents return. Checked; nothing here is
trusted. -/

namespace Blake3.OneShotOps
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)

theorem sl_eq {α : Type} {s : Slice α} {l : List α} (h : s.val = l) : s = sl l := by
  subst h; exact (sl_of_slice s).symm

/-- `a` with the elements of `o` from position `s`. -/
noncomputable def wr {α : Type} {n : Usize} (a : Array α n) (s : Usize) (o : Slice α) : Array α n :=
  Array.from_slice a (Slice.from (a.val.setSlice! s.val o.val) (by simp; scalar_tac))

theorem wr_val {α : Type} {n : Usize} (a : Array α n) (s : Usize) (o : Slice α)
    (h : s.val + o.val.length ≤ n.val) :
    (wr a s o).val = a.val.take s.val ++ o.val ++ a.val.drop (s.val + o.val.length) := by
  have ha : a.val.length = n.val := a.property
  unfold wr
  rw [Array.from_slice_val _ _ (by simp)]
  have hm : min o.val.length (a.val.length - s.val) = o.val.length := by omega
  rw [ha] at hm
  simp [List.setSlice!, hm]

theorem index_mut_range {α : Type} {n : Usize} (a : Array α n) (s e : Usize) (h : s.val ≤ e.val)
    (h' : e.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := s, «end» := e } =
    ok (sl (a.val.slice s.val e.val), wr a s) := by
  have ha : a.val.length = n.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  rw [ite_eq_left (by simp only [UScalar.le_equiv]; simp; omega)]
  simp only [bind_tc_ok, bind_ok, Result.ok.injEq, Prod.mk.injEq]
  exact ⟨sl_eq (by simp), by funext o; simp [wr]⟩

theorem index_mut_to {α : Type} {n : Usize} (a : Array α n) (e : Usize) (h' : e.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } =
    ok (sl (a.val.take e.val), wr a 0#usize) := by
  have ha : a.val.length = n.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [ite_eq_left (by simp; omega)]
  simp only [bind_tc_ok, bind_ok, Result.ok.injEq, Prod.mk.injEq]
  exact ⟨sl_eq (by simp [List.slice]), by funext o; simp [wr]⟩

theorem index_to {α : Type} {n : Usize} (a : Array α n) (e : Usize) (h' : e.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } =
    ok (sl (a.val.take e.val)) := by
  have ha : a.val.length = n.val := a.property
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left (by simp; omega)]
  simp only [Result.ok.injEq]
  exact sl_eq (by simp [List.slice])

theorem copy {α : Type} (i : core.marker.Copy α) (s src : Slice α) (h : s.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice i s src = ok src := by
  unfold core.slice.Slice.copy_from_slice
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using h))]

theorem array_index {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have ha : a.val.length = n.val := a.property
  obtain ⟨v, hv, e⟩ := eq_of_spec (Array.index_usize_spec a i (by simp; omega))
  rw [hv, e, getElem!_pos a.val i.val (by omega)]

theorem slice_index {α : Type} [Inhabited α] (a : Slice α) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i = ok (a.val[i.val]!) := by
  obtain ⟨v, hv, e⟩ := eq_of_spec (Slice.index_usize_spec a i h)
  rw [hv, e, getElem!_pos a.val i.val h]

theorem array_update {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update a i x = ok (a.set i x) := by
  have ha : a.val.length = n.val := a.property
  obtain ⟨v, hv, e⟩ := eq_of_spec (Array.update_spec a i x (by simp; omega))
  rw [hv, e]

theorem slice_update {α : Type} (a : Slice α) (i : Usize) (x : α) (h : i.val < a.val.length) :
    Slice.update a i x = ok (a.set i x) := by
  obtain ⟨v, hv, e⟩ := eq_of_spec (Slice.update_spec a i x h)
  rw [hv, e]

theorem cv_len (x : Cv) : x.val.length = 32 := x.property

/-- A block of two chaining values. -/
theorem blk_val (l r : Cv) :
    (wr (wr (Array.repeat 64#usize 0#u8) 0#usize l.to_slice) 32#usize r.to_slice).val =
      l.val ++ r.val := by
  have hl := cv_len l
  have hr := cv_len r
  have h1 : (Array.to_slice l).val = l.val := by simp [Array.to_slice]
  have h2 : (Array.to_slice r).val = r.val := by simp [Array.to_slice]
  rw [wr_val _ _ _ (by rw [h2, hr]; simp), wr_val _ _ _ (by rw [h1, hl]; simp), h1, h2, hl, hr]
  simp [List.take_append, hl]

/-- The words of the initialization vector that a register holds. -/
abbrev IV0 : List U32 := [0x6a09e667#u32, 0xbb67ae85#u32, 0x3c6ef372#u32, 0xa54ff53a#u32]

/-- The load of a register, as `SI` names it. -/
abbrev ld :=
  commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load

theorem load4 (s : Slice U32) (h : s.val.length = 4) :
    ∃ w : Array U32 4#usize, ld () s = ok w ∧ w.val = s.val := by
  refine ⟨Array.from s.val (by simpa using h), ?_, by simp⟩
  unfold ld commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load
  have e : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 4#usize } s = ok s := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    rw [ite_eq_left (by simp; omega)]
    congr 1
    apply Slice.ext
    simp [List.slice, ← h]
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, e, bind_tc_ok, bind_ok,
    core.array.TryFromArrayCopySlice.try_from]
  rw [dite_eq_left (by simpa using h)]
  simp only [bind_tc_ok, bind_ok, core.result.Result.unwrap]

theorem index4 (k : Key) (a b : Usize) (h : b.val = a.val + 4) (h' : b.val ≤ 8) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := a, «end» := b } = ok s ∧
      ∃ w : Array U32 4#usize, ld () s = ok w ∧ w.val = (k.val.drop a.val).take 4 := by
  have hk : k.val.length = 8 := k.property
  have e : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) k { start := a, «end» := b } =
      ok (sl ((k.val.drop a.val).take 4)) := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    rw [ite_eq_left (by simp only [UScalar.le_equiv]; simp; omega)]
    simp only [Result.ok.injEq]
    exact sl_eq (by simp [List.slice, h])
  have hl : (sl ((k.val.drop a.val).take 4)).val = (k.val.drop a.val).take 4 :=
    sl_val _ (by simp; scalar_tac)
  obtain ⟨w, hw, hwv⟩ := load4 (sl ((k.val.drop a.val).take 4)) (by rw [hl]; simp; omega)
  exact ⟨_, e, w, hw, by rw [hwv, hl]⟩

/-- The registers of a key and of the initialization vector. -/
theorem loads (key : Key) : ∃ s s0 s1 iv0 key0 key1,
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U32))
      compress.IV { start := 0#usize, «end» := 4#usize } = ok s ∧ ld () s = ok iv0 ∧
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U32))
      key { start := 0#usize, «end» := 4#usize } = ok s0 ∧ ld () s0 = ok key0 ∧
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U32))
      key { start := 4#usize, «end» := 8#usize } = ok s1 ∧ ld () s1 = ok key1 ∧
    iv0.val = IV0 ∧ key0.val ++ key1.val = key.val := by
  obtain ⟨s, h1, iv0, h2, h3⟩ := index4 compress.IV 0#usize 4#usize (by simp) (by simp)
  obtain ⟨s0, h4, key0, h5, h6⟩ := index4 key 0#usize 4#usize (by simp) (by simp)
  obtain ⟨s1, h7, key1, h8, h9⟩ := index4 key 4#usize 8#usize (by simp) (by simp)
  refine ⟨s, s0, s1, iv0, key0, key1, h1, h2, h4, h5, h7, h8, ?_, ?_⟩
  · rw [h3]; simp [global_simps]
  · have hk : key.val.length = 8 := key.property
    rw [h6, h9]
    have e : (List.drop 4 key.val).take 4 = List.drop 4 key.val :=
      List.take_of_length_le (by simp)
    simp [e]

theorem parent_eq : compress.PARENT = ok 4#u32 := by
  unfold compress.PARENT; rfl
theorem root_eq : compress.ROOT = ok 8#u32 := by
  unfold compress.ROOT; rfl

theorem or_zero (x : U32) : x ||| 0#u32 = x := by
  apply UScalar.eq_of_val_eq; simp

/-- The flag words that a parent gets. -/
theorem flags_eq (flags : U32) (b : Bool) :
    (if b then flags ||| 4#u32 ||| 8#u32 else flags ||| 4#u32) = flags ||| 4#u32 ||| rootFlag b := by
  cases b
  · exact (or_zero _).symm
  · rfl

end Blake3.OneShotOps
