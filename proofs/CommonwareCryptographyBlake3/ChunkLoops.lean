import CommonwareCryptographyBlake3.ChunkRounds

/-! # The loops over the blocks of a chunk

Each loop of production over full blocks steps the fold of the model.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkLoops
open ChunkFold ChunkRegs ChunkRows ChunkRounds

/-- The loop of `HashSingleChunkBlocksRootOp`. -/
scoped notation "rootLoop" => compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0

/-- `s` holds the first full blocks of `l`. -/
def Blocks (s : Slice (Array U8 64#usize)) (l : List U8) : Prop :=
  64 * s.val.length ≤ l.length ∧
    ∀ i (h : i < s.val.length), s.val[i].val = (l.drop (64 * i)).take 64

theorem next_some {T : Type} (s : Slice T) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa using h)]
  rfl

theorem next_none {T : Type} (s : Slice T) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simpa using h)]

theorem enum_some {T : Type} (s : Slice T) (c : Usize) (h : c.val < s.val.length) :
    ∃ c' : Usize, c'.val = c.val + 1 ∧
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T)
      { iter := ⟨s, c.val⟩, count := c } =
      ok (some (c, s.val[c.val]), { iter := ⟨s, c'.val⟩, count := c' }) := by
  have hs := s.property
  obtain ⟨c', h1, h2⟩ : ∃ c' : Usize, (c + 1#usize : Result Usize) = ok c' ∧ c'.val = c.val + 1 := by
    apply exists_ok
    step as ⟨c', hc'⟩
    simpa using hc'
  refine ⟨c', h2, ?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  show Std.bind (core.slice.iter.IteratorSliceIter.next ⟨s, c.val⟩) _ = _
  rw [next_some s c.val h]
  simp only [Std.bind_ok, uncurry_apply_pair, h1, h2]

theorem enum_none {T : Type} (s : Slice T) (c : Usize) (h : s.val.length ≤ c.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T)
      { iter := ⟨s, c.val⟩, count := c } = ok (none, { iter := ⟨s, c.val⟩, count := c }) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  show Std.bind (core.slice.iter.IteratorSliceIter.next ⟨s, c.val⟩) _ = _
  rw [next_none s c.val h]
  simp only [Std.bind_ok, uncurry_apply_pair]

theorem Blocks.padded {s l} (h : Blocks s l) (i : Nat) (hi : i < s.val.length) :
    Padded s.val[i] ((l.drop (64 * i)).take 64) ∧ ((l.drop (64 * i)).take 64).length = 64 := by
  have h1 := h.1
  have hl : ((l.drop (64 * i)).take 64).length = 64 := by simp; omega
  exact ⟨⟨by omega, by rw [h.2 i hi, hl]; simp⟩, hl⟩

/-- The loop over full blocks before a shorter last one. -/
theorem loop1 (hr : CompressRows) (s : Slice (Array U8 64#usize)) (l : List U8) (hs : Blocks s l)
    (ht : 64 * s.val.length < l.length) (ctr : U64) (flags : U32) :
    ∀ (n i : Nat) (cv : Key) (start : U32), i + n = s.val.length →
    ∃ c, compress.hash_single_chunk_u32x4_loop1 SI ⟨s, i⟩ () (lo cv) (hi cv) (lo compress.IV)
        (row3 ctr 64#u32 flags) (row3 ctr 64#u32 (flags ||| start)) = ok (lo c, hi c) ∧
      ∀ root, foldV ctr flags root cv start (l.drop (64 * i)) =
        foldV ctr flags root c (if n = 0 then start else 0#u32) (l.drop (64 * s.val.length)) := by
  intro n
  induction n with
  | zero =>
    intro i cv start hi
    refine ⟨cv, ?_, fun root => by simp [← hi]⟩
    rw [compress.hash_single_chunk_u32x4_loop1, next_none s i (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
  | succ n ih =>
    intro i cv start hi
    have hlt : i < s.val.length := by omega
    obtain ⟨hp, hpl⟩ := hs.padded i hlt
    obtain ⟨c, h1, h2⟩ := ih (i + 1) (compressV cv ((l.drop (64 * i)).take 64) ctr (flags ||| start)) 0#u32 (by omega)
    refine ⟨c, ?_, fun root => ?_⟩
    · rw [compress.hash_single_chunk_u32x4_loop1, next_some s i hlt]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
      rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
      rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
      rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
      have := r3_eq hr cv (lo compress.IV) s.val[i] _ ctr 64#u32 (flags ||| start) rfl hp (by rw [hpl]; rfl)
      erw [this]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [or_zero] at h1
      exact h1
    · rw [foldV_long (by simp; omega), List.drop_drop, show 64 * i + 64 = 64 * (i + 1) by omega, h2 root]
      simp

/-- The loop over the blocks of a chunk of full blocks. -/
theorem loop0 (hr : CompressRows) (s : Slice (Array U8 64#usize)) (l : List U8) (hs : Blocks s l)
    (ht : 64 * s.val.length = l.length) (ctr : U64) (flags root : U32) (last : Usize)
    (hlast : last.val + 1 = s.val.length) :
    ∀ (n : Nat) (i : Usize) (cv : Key) (start : U32), i.val + n + 1 = s.val.length →
    (n = 0 → start = 0#u32) →
    ∃ c, compress.hash_single_chunk_u32x4_loop0 SI { iter := ⟨s, i.val⟩, count := i } () (lo cv) (hi cv)
        (lo compress.IV) (row3 ctr 64#u32 flags) last (row3 ctr 64#u32 (flags ||| 2#u32 ||| root))
        (row3 ctr 64#u32 (flags ||| start)) = ok (lo c, hi c) ∧
      foldV ctr flags root cv start (l.drop (64 * i.val)) = c := by
  intro n
  induction n with
  | zero =>
    intro i cv start hi hst
    have hlt : i.val < s.val.length := by omega
    obtain ⟨hp, hpl⟩ := hs.padded i.val hlt
    obtain ⟨i', hi', hn⟩ := enum_some s i hlt
    refine ⟨_, ?_, rfl⟩
    rw [compress.hash_single_chunk_u32x4_loop0, hn]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [ite_eq_left (UScalar.eq_of_val_eq (by omega))]
    simp only [Std.bind_ok]
    rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
    rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
    rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
    rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
    have := r3_eq hr cv (lo compress.IV) s.val[i.val] _ ctr 64#u32 (flags ||| 2#u32 ||| root) rfl hp (by rw [hpl]; rfl)
    erw [this]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [compress.hash_single_chunk_u32x4_loop0, enum_none s i' (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [hst rfl, foldV_short (by simp; omega), or_zero, List.take_of_length_le (by simp; omega)]
  | succ n ih =>
    intro i cv start hi hst
    have hlt : i.val < s.val.length := by omega
    obtain ⟨hp, hpl⟩ := hs.padded i.val hlt
    obtain ⟨i', hi', hn⟩ := enum_some s i hlt
    obtain ⟨c, h1, h2⟩ := ih i' (compressV cv ((l.drop (64 * i.val)).take 64) ctr (flags ||| start)) 0#u32 (by omega) (fun _ => rfl)
    refine ⟨c, ?_, ?_⟩
    · rw [compress.hash_single_chunk_u32x4_loop0, hn]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [ite_eq_right (fun h => by have := congrArg UScalar.val h; omega)]
      simp only [Std.bind_ok]
      rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
      rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
      rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
      rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
      have := r3_eq hr cv (lo compress.IV) s.val[i.val] _ ctr 64#u32 (flags ||| start) rfl hp (by rw [hpl]; rfl)
      erw [this]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [or_zero] at h1
      exact h1
    · rw [foldV_long (by simp; omega), List.drop_drop, show 64 * i.val + 64 = 64 * i'.val by omega, h2]

/-- The first flag of block `i`. -/
def startFlag (i : Usize) : U32 := if i = 0#usize then 1#u32 else 0#u32

theorem startFlag_eq (i : Usize) :
    (if i = 0#usize then compress.CHUNK_START else ok 0#u32) = ok (startFlag i) := by
  unfold startFlag; split <;> simp [start_eq]

theorem lastFlag_eq (i last : Usize) :
    (if i = last then (do let i2 ← compress.CHUNK_END; let i3 ← compress.ROOT; ok (i2 ||| i3)) else ok 0#u32) =
      ok (if i = last then 2#u32 ||| 8#u32 else 0#u32) := by
  split <;> simp [end_eq, root_eq]

theorem row3_zero (len flags : U32) (h) :
    Array.make 4#usize [0#u32, 0#u32, len, flags] h = row3 0#u64 len flags := by
  have h0 : ctrHi 0#u64 = 0#u64 := by
    have := shr_eq 0#u64
    obtain ⟨v, h1, h2⟩ := exists_ok (m := (0#u64 >>> 32#i32 : Result U64)) (p := fun v => v = 0#u64) (by
      step as ⟨v, hv⟩
      exact UScalar.eq_of_val_eq (by simp [hv]))
    rw [h1, Result.ok.injEq] at this
    rw [← this, h2]
  apply array_ext
  simp only [row3, h0]
  rfl

/-- One step of the loop of `HashSingleChunkBlocksRootOp`. -/
theorem root_step (hr : CompressRows) (s : Slice (Array U8 64#usize)) (l : List U8) (hs : Blocks s l)
    (last : Usize) (i : Usize) (cv : Key) (hlt : i.val < s.val.length) :
    ∃ i' : Usize, i'.val = i.val + 1 ∧
    rootLoop SI { iter := ⟨s, i.val⟩, count := i } () (lo compress.IV) (lo cv) (hi cv) last 6#usize =
      rootLoop SI { iter := ⟨s, i'.val⟩, count := i' } () (lo compress.IV)
        (lo (compressV cv ((l.drop (64 * i.val)).take 64) 0#u64
          (startFlag i ||| if i = last then 2#u32 ||| 8#u32 else 0#u32)))
        (hi (compressV cv ((l.drop (64 * i.val)).take 64) 0#u64
          (startFlag i ||| if i = last then 2#u32 ||| 8#u32 else 0#u32))) last 6#usize := by
  obtain ⟨hp, hpl⟩ := hs.padded i.val hlt
  obtain ⟨i', hi', hn⟩ := enum_some s i hlt
  refine ⟨i', hi', ?_⟩
  conv_lhs => rw [compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0, hn]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [startFlag_eq, Std.bind_ok, lastFlag_eq, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
  rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
  rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
  rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
  simp only [load_make, Std.bind_ok]
  simp only [row3_zero]
  refine (body_eq (lo cv) (hi cv) (lo compress.IV) _ _ _ _ _ fun c0 c1 =>
    rootLoop SI { iter := ⟨s, i'.val⟩, count := i' } () (lo compress.IV) c0 c1 last 6#usize).trans ?_
  have := r3_eq hr cv (lo compress.IV) s.val[i.val] _ 0#u64 64#u32
    (startFlag i ||| if i = last then 2#u32 ||| 8#u32 else 0#u32) rfl hp (by rw [hpl]; rfl)
  erw [this]
  simp only [Std.bind_ok, uncurry_apply_pair]

/-- The loop of `HashSingleChunkBlocksRootOp`. -/
theorem root_loop (hr : CompressRows) (s : Slice (Array U8 64#usize)) (l : List U8) (hs : Blocks s l)
    (ht : 64 * s.val.length = l.length) (last : Usize) (hlast : last.val + 1 = s.val.length) :
    ∀ (n : Nat) (i : Usize) (cv : Key), i.val + n + 1 = s.val.length →
    ∃ c, rootLoop SI { iter := ⟨s, i.val⟩, count := i } () (lo compress.IV) (lo cv) (hi cv)
        last 6#usize = ok (lo c, hi c) ∧
      foldV 0#u64 0#u32 8#u32 cv (startFlag i) (l.drop (64 * i.val)) = c := by
  intro n
  induction n with
  | zero =>
    intro i cv hi
    obtain ⟨i', hi', h⟩ := root_step hr s l hs last i cv (by omega)
    refine ⟨_, ?_, rfl⟩
    rw [h, compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0, enum_none s i' (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [ite_eq_left (UScalar.eq_of_val_eq (by omega)), foldV_short (by simp; omega), zero_or, or3,
      List.take_of_length_le (by simp; omega)]
  | succ n ih =>
    intro i cv hi
    obtain ⟨i', hi', h⟩ := root_step hr s l hs last i cv (by omega)
    rw [ite_eq_right (fun h => by have := congrArg UScalar.val h; omega), or_zero] at h
    obtain ⟨c, h1, h2⟩ := ih i' (compressV cv ((l.drop (64 * i.val)).take 64) 0#u64 (startFlag i)) (by omega)
    refine ⟨c, h.trans h1, ?_⟩
    rw [foldV_long (by simp; omega), List.drop_drop, show 64 * i.val + 64 = 64 * i'.val by omega, ← h2, zero_or]
    congr 1
    unfold startFlag
    rw [ite_eq_right (fun h => by have := congrArg UScalar.val h; simp at this; omega)]

end ChunkLoops
end Blake3
