import CommonwareCryptographyBlake3.OneShotLoop
import CommonwareCryptographyBlake3.OneShot4

/-! # The one-shot hasher

`hash_slice_single_dispatch` returns the value of the tree of the model for every length: one chunk,
the lengths that have their own operation, and any other. The length must leave room for one more
chunk in `usize`, as that of every slice does in Rust: with `2 ^ 54 - 1` full chunks and a last
incomplete one, production's stack of 54 values overflows. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3

theorem oneShot (hch : ChunkSpec) (hp : ParentSpec) (hk : Kernel4) (ht : TreeSpec) : OneShot := by
  intro key s ctr flags b hfit hctr
  by_cases h : s.val.length ≤ 1024
  · rw [hch.dispatch key s ctr flags b h, ht.leaf key s.val ctr flags _ h]
  have hslice := OneShotLoop.hash_slice hch hp ht key s ctr flags b (by omega) hfit hctr
  have hlanes : ¬ commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.U32_LANES = 8#usize := by
    simp [global_simps]
  have hlen : (Slice.len s).val = s.val.length := by simp
  unfold simd.hash_slice_single_dispatch commonware_simd.dispatch.dispatch
  simp only []
  rw [ite_eq_right (by have := hlen; clear hslice; scalar_tac)]
  split
  · rename_i h4
    have hl : s.val.length = 4096 := by rw [← hlen]; exact h4
    obtain ⟨cs, tl, h1, h2, -, h3⟩ := OneShotRow.as_chunks 1024#usize (by simp) s
    have e : (1024#usize).val = 1024 := by simp
    rw [e, hl] at h2 h3
    have hcl : Slice.len cs = 4#usize := UScalar.eq_of_val_eq (by simp [h2])
    simp only [h1, core.array.TryFromSharedArraySlice.try_from, uncurry_apply_pair, bind_ok, bind_tc_ok]
    rw [dite_eq_left hcl]
    simp only [core.result.Result.unwrap, bind_ok, bind_tc_ok]
    exact OneShot4.hash4 hp hk ht key _ ctr flags b s.val hl
      (by intro i hi; rw [Array.from_val]; exact h3 i (by omega)) (by rw [hl] at hctr; omega)
  · unfold simd.Hash8ChunksOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
    simp only [OneShotRow.lanes, bind_ok, bind_tc_ok]
    rw [ite_eq_right hlanes]
    exact hslice
  · unfold simd.Hash16ChunksOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
    simp only [OneShotRow.lanes, bind_ok, bind_tc_ok]
    rw [ite_eq_right hlanes]
    exact hslice
  · exact hslice

end Blake3
