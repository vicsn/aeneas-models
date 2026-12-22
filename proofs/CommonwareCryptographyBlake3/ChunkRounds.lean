import CommonwareCryptographyBlake3.ChunkRows

/-! # The rounds that `HashSingleChunkBlocksRootOp` writes out

Its six rounds with a permutation and a seventh without are the loop of `compress_block_u32x4_r3`.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkRounds
open ChunkFold ChunkRegs ChunkRows

/-- The six rounds of `HashSingleChunkBlocksRootOp`. -/
scoped notation "sixRounds" => compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0_loop0

theorem next_i32 (i e : I32) (h : i.val < e.val) : ∃ i' : I32, i'.val = i.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := i, «end» := e } =
      ok (some i, { start := i', «end» := e }) := by
  have : WP.spec (core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := i, «end» := e })
      fun r => r.1 = some i ∧ r.2.start.val = i.val + 1 ∧ r.2.end = e := by
    have hb : i.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp [core.iter.range.IteratorRange.next, core.iter.range.IScalarStep, h,
      core.iter.range.IScalarStep.forward_checked, core.cmp.impls.PartialOrdI32.lt]
    split <;> simp_all
  obtain ⟨⟨o, s, e'⟩, h1, rfl, h3, rfl⟩ := exists_ok this
  exact ⟨s, h3, h1⟩

theorem next_i32_none (i e : I32) (h : e.val ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := i, «end» := e } =
      ok (none, { start := i, «end» := e }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.IScalarStep, core.cmp.impls.PartialOrdI32.lt, h]

theorem next_usize (i e : Usize) (h : i.val < e.val) : ∃ i' : Usize, i'.val = i.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := e } =
      ok (some i, { start := i', «end» := e }) := by
  have : WP.spec (core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := e })
      fun r => r.1 = some i ∧ r.2.start.val = i.val + 1 ∧ r.2.end = e := by
    step as ⟨o, r, h1⟩
    rw [ite_eq_left h] at r
    exact ⟨r.1, r.2, h1⟩
  obtain ⟨⟨o, s, e'⟩, h1, rfl, h3, rfl⟩ := exists_ok this
  exact ⟨s, h3, h1⟩

theorem next_usize_none (i e : Usize) (h : e.val ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := e } =
      ok (none, { start := i, «end» := e }) := by
  apply eq_ok
  step as ⟨o, r, h1⟩
  rw [ite_eq_right (by omega)] at r
  obtain ⟨o, s, e'⟩ := o
  simp_all

theorem rounds_eq : ∀ (k : Nat) (i : I32) (j : Usize), i.val + k = 6 → j.val + k = 6 →
    ∀ (r0 r1 r2 r3 : Array U32 4#usize) (b : Array (Array U32 4#usize) 4#usize),
    compress.compress_block_u32x4_r3_loop SI { start := i, «end» := 7#i32 } () r0 r1 r2 r3 b =
      (do
        let (b', r0', r1', r2', r3') ← sixRounds SI { start := j, «end» := 6#usize } () b r0 r1 r2 r3
        compress.round_u32x4_portable SI () r0' r1' r2' r3' b') := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj r0 r1 r2 r3 b
    obtain ⟨i', hi', hn⟩ := next_i32 i 7#i32 (by simp; omega)
    rw [compress.compress_block_u32x4_r3_loop, compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0_loop0,
      hn, next_usize_none j 6#usize (by simp; omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    conv_rhs => rw [← Std.bind_pure (compress.round_u32x4_portable SI () r0 r1 r2 r3 b)]
    congr 1
    funext ⟨a0, a1, a2, a3⟩
    simp only [uncurry_apply_pair]
    rw [ite_eq_right (by scalar_tac), compress.compress_block_u32x4_r3_loop, next_i32_none i' 7#i32 (by simp; omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
  | succ k ih =>
    intro i j hi hj r0 r1 r2 r3 b
    obtain ⟨i', hi', hn⟩ := next_i32 i 7#i32 (by simp; omega)
    obtain ⟨j', hj', hn'⟩ := next_usize j 6#usize (by simp; omega)
    rw [compress.compress_block_u32x4_r3_loop, compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop0_loop0, hn, hn']
    simp only [Std.bind_ok, uncurry_apply_pair, Std.bind_assoc]
    congr 1
    funext ⟨a0, a1, a2, a3⟩
    simp only [uncurry_apply_pair]
    rw [ite_eq_left (by scalar_tac)]
    simp only [Std.bind_assoc]
    congr 1
    funext b1
    exact ih i' j' (by omega) (by omega) a0 a1 a2 a3 b1

/-- The body of the loop of `HashSingleChunkBlocksRootOp`, from loaded registers. -/
theorem body_eq {β : Type} (cv0 cv1 iv0 m0 m1 m2 m3 r3 : Array U32 4#usize)
    (f : Array U32 4#usize → Array U32 4#usize → Result β) :
    (do
      let t ← SI.u32x4_unzip_lo () m0 m1
      let t1 ← SI.u32x4_unzip_hi () m0 m1
      let t2 ← SI.u32x4_unzip_lo () m2 m3
      let t3 ← SI.u32x4_shuffle 147#i32 () t2
      let t4 ← SI.u32x4_unzip_hi () m2 m3
      let t5 ← SI.u32x4_shuffle 147#i32 () t4
      let (b, r0, r1, r2, r31) ← sixRounds SI { start := 0#usize, «end» := 6#usize } ()
          (Array.make 4#usize [ t, t1, t3, t5 ]) cv0 cv1 iv0 r3
      let (r01, r11, r21, r32) ← compress.round_u32x4_portable SI () r0 r1 r2 r31 b
      let cv01 ← SI.u32x4_xor () r01 r21
      let cv11 ← SI.u32x4_xor () r11 r32
      f cv01 cv11) =
    (do
      let (o0, o1) ← compress.compress_block_u32x4_r3 SI () cv0 cv1 iv0 m0 m1 m2 m3 r3
      f o0 o1) := by
  unfold compress.compress_block_u32x4_r3
  simp only [Std.bind_assoc]
  congr 1; funext t
  congr 1; funext t1
  congr 1; funext t2
  congr 1; funext t3
  congr 1; funext t4
  congr 1; funext t5
  rw [rounds_eq 6 0#i32 0#usize (by simp) (by simp)]
  simp only [Std.bind_assoc]
  congr 1; funext ⟨b, r0, r1, r2, r3⟩
  simp only [uncurry_apply_pair]
  congr 1; funext ⟨r0, r1, r2, r3⟩
  simp only [uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
  rfl

end ChunkRounds
end Blake3
