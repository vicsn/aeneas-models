import CommonwareCryptographyBlake3.Kernel4Mem
import CommonwareCryptographyBlake3.CompressExternals

/-! # Hashing four chunks at once

`hash_4_chunks_u32x4` returns the leaves of the model for its four chunks: every lane of the block
loop goes through the loop of `chunk`. Checked; nothing here is trusted. -/

set_option maxHeartbeats 2000000

namespace Blake3
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3

namespace Kernel4
open Kernel4Ops Kernel4Round Kernel4Mem

theorem to_slice_val {α : Type} {n : Usize} (a : Array α n) : (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

/-- What the model does from byte `p` of a chunk on. -/
noncomputable def tail (s : Slice U8) (ctr : U64) (flags root : U32) (cv : Key) (p : Usize)
    (start : U32) : Result Cv := do
  let (cv, p, start) ← formal.environment.model.chunk_loop s ctr flags cv p start
  let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
    { start := p }
  let a ← formal.environment.model.compress cv s ctr
    (flags ||| start ||| formal.environment.model.CHUNK_END ||| root)
  formal.environment.model.cv_bytes a

theorem chunk_eq (key : Key) (s : Slice U8) (ctr : U64) (flags root : U32) :
    formal.environment.model.chunk key s ctr flags root = tail s ctr flags root key 0#usize 1#u32 := by
  unfold formal.environment.model.chunk tail formal.environment.model.CHUNK_START
  simp only [lift, Aeneas.Std.bind_ok]

theorem left (s : Slice U8) (hs : s.val.length = 1024) (p : Usize) (h : p.val ≤ 1024) :
    ∃ r : Usize, Slice.len s - p = ok r ∧ r.val = 1024 - p.val := by
  have hl : (Slice.len s).val = 1024 := by simpa using hs
  obtain ⟨r, h1, h2, -⟩ := of_spec (Usize.sub_spec (x := Slice.len s) (y := p) (by omega))
  exact ⟨r, h1, by omega⟩

/-- A block that is not the last. -/
theorem tail_step (s : Slice U8) (hs : s.val.length = 1024) (ctr : U64) (flags root : U32)
    (cv cv' : Key) (p : Usize) (start : U32) (h : p.val + 64 < 1024) (b : Slice U8)
    (hb : b.val = (s.val.drop p.val).take 64)
    (hc : formal.environment.model.compress cv b ctr (flags ||| start) = ok cv') :
    ∃ p' : Usize, p'.val = p.val + 64 ∧
      tail s ctr flags root cv p start = tail s ctr flags root cv' p' 0#u32 := by
  obtain ⟨r, h1, h1'⟩ := left s hs p (by omega)
  obtain ⟨p', h2, h2'⟩ := Kernel4Model.addu p 64#usize (by show _ + 64 < _; omega)
  have h2' : p'.val = p.val + 64 := h2'
  obtain ⟨b', h3, h4, -⟩ := of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := p, «end» := p' } s (by show p.val ≤ p'.val; omega) (by show p'.val ≤ s.val.length; omega))
  have : b' = b := by
    apply (Slice.eq_iff _ _).2
    rw [h4, hb]
    show List.slice p.val p'.val s.val = _
    simp [List.slice, h2']
  subst this
  refine ⟨p', h2', ?_⟩
  unfold tail
  rw [formal.environment.model.chunk_loop.eq_1]
  show Aeneas.Std.bind (Aeneas.Std.bind (Slice.len s - p) _) _ = _
  have hB : formal.environment.model.BLOCK = 64#usize := by unfold formal.environment.model.BLOCK; rfl
  rw [h1, Aeneas.Std.bind_ok, hB, ite_eq_left (by show (64 : Nat) < r.val; omega), h2, Aeneas.Std.bind_ok,
    Slice.index_SliceIndexRangeUsizeSliceInst, h3, Aeneas.Std.bind_ok]
  simp only [lift, Aeneas.Std.bind_ok]
  rw [hc, Aeneas.Std.bind_ok]

/-- The last block. -/
theorem tail_last (s : Slice U8) (hs : s.val.length = 1024) (ctr : U64) (flags root : U32)
    (cv cv' : Key) (p : Usize) (start : U32) (h : p.val = 960) (b : Slice U8)
    (hb : b.val = (s.val.drop p.val).take 64)
    (hc : formal.environment.model.compress cv b ctr (flags ||| start ||| 2#u32 ||| root) = ok cv') :
    tail s ctr flags root cv p start = formal.environment.model.cv_bytes cv' := by
  obtain ⟨r, h1, h1'⟩ := left s hs p (by omega)
  obtain ⟨b', h3, h4, -⟩ := of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := p } s (by show p.val ≤ s.val.length; omega))
  have : b' = b := by
    apply (Slice.eq_iff _ _).2
    rw [h4, hb, List.take_of_length_le (by simp; omega)]
  subst this
  unfold tail
  rw [formal.environment.model.chunk_loop.eq_1]
  show Aeneas.Std.bind (Aeneas.Std.bind (Slice.len s - p) _) _ = _
  have hB : formal.environment.model.BLOCK = 64#usize := by unfold formal.environment.model.BLOCK; rfl
  have hE : formal.environment.model.CHUNK_END = 2#u32 := by unfold formal.environment.model.CHUNK_END; rfl
  rw [h1, Aeneas.Std.bind_ok, hB, ite_eq_right (by show ¬ (64 : Nat) < r.val; omega), Aeneas.Std.bind_ok, hE]
  show Aeneas.Std.bind (core.slice.index.Slice.index _ _ _) _ = _
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, h3, Aeneas.Std.bind_ok, hc, Aeneas.Std.bind_ok]

/-- The flag of block `b`. -/
def endFlag (b : Nat) : U32 := if b = 15 then 2#u32 else 0#u32

theorem flag_eq (b : Usize) :
    (if b = 15#usize then compress.CHUNK_END else ok 0#u32) = ok (endFlag b.val) := by
  unfold endFlag
  by_cases e : b = 15#usize
  · subst e
    rw [ite_eq_left rfl]
    show compress.CHUNK_END = ok 2#u32
    unfold compress.CHUNK_END
    rfl
  · have : ¬ b.val = 15 := fun h => e (UScalar.eq_of_val_eq h)
    rw [ite_eq_right e, ite_eq_right this]

/-- The prefetches of the kernel read blocks that exist, and do nothing. -/
theorem prefetch (i : Usize) (it : core.ops.range.Range Usize)
    (c0 c1 c2 c3 : Slice (Array U8 64#usize))
    (h0 : c0.val.length = 16) (h1 : c1.val.length = 16) (h2 : c2.val.length = 16)
    (h3 : c3.val.length = 16) : (if i < 16#usize then (do
      let a3 ← Slice.index_usize c0 i
      let s ← lift (Array.to_slice a3)
      SI.prefetch_read () s
      let a4 ← Slice.index_usize c1 i
      let s1 ← lift (Array.to_slice a4)
      SI.prefetch_read () s1
      let a5 ← Slice.index_usize c2 i
      let s2 ← lift (Array.to_slice a5)
      SI.prefetch_read () s2
      let a6 ← Slice.index_usize c3 i
      let s3 ← lift (Array.to_slice a6)
      SI.prefetch_read () s3
      ok it) else ok it) = ok it := by
  by_cases hlt : i < 16#usize
  · have hlt' : i.val < 16 := hlt
    rw [ite_eq_left hlt, sindex_eq c0 i (by omega), sindex_eq c1 i (by omega),
      sindex_eq c2 i (by omega), sindex_eq c3 i (by omega)]
    simp only [lift, Aeneas.Std.bind_ok, commonware_simd.core.Simd.prefetch_read.default]
  · rw [ite_eq_right hlt]

/-- One turn of the block loop of the kernel compresses a block in each lane. -/
theorem body (hr : RotateRight) (b : Usize) (hb : b.val < 16) (flags bf : U32) (A A' : Reg)
    (CV : Array Reg 8#usize) (D : Array U32 64#usize) (c0 c1 c2 c3 : Slice (Array U8 64#usize))
    (h0 : c0.val.length = 16) (h1 : c1.val.length = 16) (h2 : c2.val.length = 16)
    (h3 : c3.val.length = 16) :
    ∃ (b' : Usize) (CV' : Array Reg 8#usize) (D' : Array U32 64#usize), b'.val = b.val + 1 ∧
      simd.hash_4_chunks_u32x4_loop1 SI { start := b, «end» := 16#usize } () flags A A' CV D c0 c1 c2 c3 bf =
        simd.hash_4_chunks_u32x4_loop1 SI { start := b', «end» := 16#usize } () flags A A' CV' D' c0 c1 c2 c3 flags ∧
      ∀ l < 4, ∀ (cv : Key) (ctr hi : U64), Lane CV l cv → A.val[l]! = UScalar.cast .U32 ctr →
        ctr >>> 32#i32 = ok hi → A'.val[l]! = UScalar.cast .U32 hi →
        ∃ cv', formal.environment.model.compress cv
          (Array.to_slice ([c0.val[b.val]!, c1.val[b.val]!, c2.val[b.val]!, c3.val[b.val]!][l]!)) ctr (bf ||| endFlag b.val) = ok cv' ∧
          Lane CV' l cv' := by
  obtain ⟨b', hb', hn⟩ := next_some b 16#usize (by show _ < 16; omega)
  obtain ⟨i, hi, hi'⟩ := Kernel4Model.addu b 2#usize (by show _ + 2 < _; omega)
  obtain ⟨D', hD, LD⟩ := load16 (Array.make 4#usize [c0.val[b.val]!, c1.val[b.val]!, c2.val[b.val]!, c3.val[b.val]!]) D
  obtain ⟨CV', hC, LC⟩ := Kernel4Compress.compress4 hr CV
    (Array.make 4#usize [Array.repeat 4#usize compress.IV.val[0]!, Array.repeat 4#usize compress.IV.val[1]!,
      Array.repeat 4#usize compress.IV.val[2]!, Array.repeat 4#usize compress.IV.val[3]!]) D' A A'
    (Array.repeat 4#usize 64#u32) (Array.repeat 4#usize (bf ||| endFlag b.val)) (by
      have e : compress.IV = formal.environment.model.IV := by
        unfold compress.IV formal.environment.model.IV; rfl
      intro i hi l hl
      rw [e]
      interval_cases i <;> exact splat_lane _ l hl)
  refine ⟨b', CV', D', hb', ?_, ?_⟩
  · have iv : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 → Array.index_usize compress.IV i = ok compress.IV.val[k]! :=
      fun i k h hk => h ▸ index_eq _ i (by rw [h]; exact hk)
    rw [simd.hash_4_chunks_u32x4_loop1.eq_1, hn, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (b + 2#usize) _ = _
    rw [hi, Aeneas.Std.bind_ok, prefetch i _ c0 c1 c2 c3 h0 h1 h2 h3, Aeneas.Std.bind_ok, sindex_eq c0 b (by omega), Aeneas.Std.bind_ok, sindex_eq c1 b (by omega), Aeneas.Std.bind_ok,
      sindex_eq c2 b (by omega), Aeneas.Std.bind_ok, sindex_eq c3 b (by omega), Aeneas.Std.bind_ok, hD, Aeneas.Std.bind_ok, flag_eq, Aeneas.Std.bind_ok]
    simp only [lift, Aeneas.Std.bind_ok, simd.no_hoist, simd.keep_in_mem, core.hint.black_box]
    rw [iv 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok]
    simp only [load_raw, Aeneas.Std.bind_ok, iv 1#usize 1 rfl (by decide), iv 2#usize 2 rfl (by decide), iv 3#usize 3 rfl (by decide)]
    exact (congrArg (fun x => Aeneas.Std.bind x fun cv1 => simd.hash_4_chunks_u32x4_loop1 SI
      { start := b', «end» := 16#usize } () flags A A' cv1 D' c0 c1 c2 c3 flags) hC).trans
      (Aeneas.Std.bind_ok _ _)
  · intro l hl cv ctr hi hcv ha hh ha'
    exact LC l hl cv _ ctr hi _ hcv (by simp [Array.to_slice]) (by
      intro w hw
      rw [LD l hl w hw, to_slice_val, Array.make_val]) ha hh ha' (splat_lane _ l hl) (splat_lane _ l hl)

theorem or_zero (x : U32) : x ||| 0#u32 = x := by
  apply UScalar.eq_of_val_eq
  simp

/-- The block loop, from block `b` on. -/
theorem blocks (hr : RotateRight) (flags : U32) (A A' : Reg)
    (c0 c1 c2 c3 : Slice (Array U8 64#usize))
    (h0 : c0.val.length = 16) (h1 : c1.val.length = 16) (h2 : c2.val.length = 16)
    (h3 : c3.val.length = 16) : ∀ (k : Nat) (b : Usize) (start : U32) (CV : Array Reg 8#usize)
    (D : Array U32 64#usize), 15 - b.val = k → b.val < 16 →
    ∃ CV' : Array Reg 8#usize,
      simd.hash_4_chunks_u32x4_loop1 SI { start := b, «end» := 16#usize } () flags A A' CV D c0 c1 c2 c3
        (flags ||| start) = ok CV' ∧
      ∀ l < 4, ∀ (cv : Key) (ctr hi : U64) (s : Slice U8) (p : Usize), Lane CV l cv →
        A.val[l]! = UScalar.cast .U32 ctr → ctr >>> 32#i32 = ok hi → A'.val[l]! = UScalar.cast .U32 hi →
        s.val.length = 1024 → p.val = b.val * 64 →
        (∀ b < 16, ([c0.val[b]!, c1.val[b]!, c2.val[b]!, c3.val[b]!][l]!).val = (s.val.drop (b * 64)).take 64) →
        ∃ cv', tail s ctr flags 0#u32 cv p start = formal.environment.model.cv_bytes cv' ∧ Lane CV' l cv' := by
  intro k
  induction k with
  | zero =>
    intro b start CV D hk hb
    obtain ⟨b', CV', D', hb', he, L⟩ := body hr b hb flags (flags ||| start) A A' CV D c0 c1 c2 c3 h0 h1 h2 h3
    refine ⟨CV', ?_, fun l hl cv ctr hi s p hcv ha hh ha' hs hp hc => ?_⟩
    · rw [he, simd.hash_4_chunks_u32x4_loop1.eq_1, next_none _ _ (by show 16 ≤ _; omega), Aeneas.Std.bind_ok]
      rfl
    · obtain ⟨cv', f, hcv'⟩ := L l hl cv ctr hi hcv ha hh ha'
      refine ⟨cv', tail_last s hs ctr flags 0#u32 cv cv' p start (by omega)
        (Array.to_slice ([c0.val[b.val]!, c1.val[b.val]!, c2.val[b.val]!, c3.val[b.val]!][l]!)) ?_ ?_, hcv'⟩
      · rw [hp, ← hc b.val hb]; simp [Array.to_slice]
      · rw [or_zero]
        have : endFlag b.val = 2#u32 := by unfold endFlag; rw [ite_eq_left (by omega)]
        rw [← this]; exact f
  | succ k ih =>
    intro b start CV D hk hb
    obtain ⟨b', CV1, D', hb', he, L⟩ := body hr b hb flags (flags ||| start) A A' CV D c0 c1 c2 c3 h0 h1 h2 h3
    obtain ⟨CV', e1, L1⟩ := ih b' 0#u32 CV1 D' (by omega) (by omega)
    rw [or_zero] at e1
    refine ⟨CV', by rw [he, e1], fun l hl cv ctr hi s p hcv ha hh ha' hs hp hc => ?_⟩
    obtain ⟨cv1, f, hcv1⟩ := L l hl cv ctr hi hcv ha hh ha'
    have : endFlag b.val = 0#u32 := by unfold endFlag; rw [ite_eq_right (by omega)]
    rw [this, or_zero] at f
    obtain ⟨p', hp', ht⟩ := tail_step s hs ctr flags 0#u32 cv cv1 p start (by omega)
      (Array.to_slice ([c0.val[b.val]!, c1.val[b.val]!, c2.val[b.val]!, c3.val[b.val]!][l]!))
      (by rw [hp, ← hc b.val hb]; simp [Array.to_slice]) f
    rw [ht]
    exact L1 l hl cv1 ctr hi s p' hcv1 ha hh ha' hs (by omega) hc

theorem chunks (a : Array U8 1024#usize) : ∃ (c : Slice (Array U8 64#usize)) (r : Slice U8),
    core.slice.Slice.as_chunks 64#usize (Array.to_slice a) = ok (c, r) ∧ c.val.length = 16 ∧
    ∀ b < 16, (c.val[b]!).val = (a.val.drop (b * 64)).take 64 := by
  have hl : (Array.to_slice a).val.length = 1024 := by simp [Array.to_slice]
  have hq : (List.arrayChunks 64#usize (Array.to_slice a).val).length = 16 := by
    rw [List.arrayChunks_length, hl]; rfl
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right (by decide)]
  refine ⟨_, _, rfl, by rw [Slice.from_val]; exact hq, fun b hb => ?_⟩
  simp only [Slice.from_val]
  rw [getElem!_pos _ _ (by omega)]
  simp only [List.arrayChunks, List.getElem_ofFn, List.arrayChunk, Array.from_val]
  simp [Array.to_slice]

end Kernel4

open Kernel4 Kernel4Ops Kernel4Round Kernel4Mem in
/-- The kernel on four chunks returns the four leaves of the model. -/
theorem kernel4_of_rotate (hr : RotateRight) (hb : BytesSpec) : Kernel4 := by
  intro key chunks ctr flags out ho hctr
  obtain ⟨A, A', e1, -, LA⟩ := counters ctr hctr 4 0#usize (Array.repeat 4#usize 0#u32)
    (Array.repeat 4#usize 0#u32) rfl (by decide)
  obtain ⟨CV, e2, LC⟩ := splat key
  obtain ⟨c0, r0, d0, n0, C0⟩ := Kernel4.chunks chunks.val[0]!
  obtain ⟨c1, r1, d1, n1, C1⟩ := Kernel4.chunks chunks.val[1]!
  obtain ⟨c2, r2, d2, n2, C2⟩ := Kernel4.chunks chunks.val[2]!
  obtain ⟨c3, r3, d3, n3, C3⟩ := Kernel4.chunks chunks.val[3]!
  obtain ⟨CV', e3, LB⟩ := blocks hr flags A A' c0 c1 c2 c3 n0 n1 n2 n3 15 0#usize 1#u32 CV
    (Array.repeat 64#usize 0#u32) rfl (by decide)
  obtain ⟨R, e4, hR, LR⟩ := store8 hb CV' out ho
  have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 4 → Array.index_usize chunks i = ok chunks.val[k]! :=
    fun i k h hk => h ▸ index_eq chunks i (by rw [h]; exact hk)
  have hstart : compress.CHUNK_START = ok 1#u32 := by unfold compress.CHUNK_START; rfl
  refine ⟨R, ?_, hR, fun i hi c hc => ?_⟩
  · unfold simd.hash_4_chunks_u32x4
    show Aeneas.Std.bind (simd.hash_4_chunks_u32x4_loop0 _ ctr _ _) _ = _
    rw [e1, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (simd.no_hoist key) _ = _
    simp only [simd.no_hoist, core.hint.black_box, lift, Aeneas.Std.bind_ok]
    rw [e2, Aeneas.Std.bind_ok, ix 0#usize 0 rfl (by decide), ix 1#usize 1 rfl (by decide), ix 2#usize 2 rfl (by decide), ix 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, d0, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (ok chunks.val[1]!) _ = _
    rw [Aeneas.Std.bind_ok, d1, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (ok chunks.val[2]!) _ = _
    rw [Aeneas.Std.bind_ok, d2, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind (ok chunks.val[3]!) _ = _
    rw [Aeneas.Std.bind_ok, d3, Aeneas.Std.bind_ok]
    show Aeneas.Std.bind compress.CHUNK_START _ = _
    rw [hstart, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, e4]
  · obtain ⟨hi0, hh, -⟩ := of_spec (U64.ShiftRight_IScalar_spec c 32#i32 (by decide) (by decide))
    obtain ⟨a1, a2⟩ := LA i hi (Nat.zero_le _) c hi0 hc hh
    obtain ⟨cv', f, hcv⟩ := LB i hi key c hi0 (Array.to_slice chunks.val[i]!) 0#usize (LC i hi) a1 hh a2
      (by simp [Array.to_slice]) (by simp) (by
        intro b hb'
        rw [to_slice_val]
        interval_cases i
        · exact C0 b hb'
        · exact C1 b hb'
        · exact C2 b hb'
        · exact C3 b hb')
    have hs : sl (chunks.val[i]!).val = Array.to_slice chunks.val[i]! := by
      rw [← sl_of_slice (Array.to_slice chunks.val[i]!)]; simp [Array.to_slice]
    rw [LR i hi cv' hcv]
    unfold chunkV
    rw [hs, chunk_eq, f, hb.model, valOf_ok]

/-- The scalar backend rotates each lane. -/
theorem rotateRight : RotateRight := by
  intro N v hN
  refine ⟨Array.from (v.val.map fun x => core.num.U32.rotate_right x N) (by simp), ?_, Array.from_val _ _⟩
  · show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right N () v = _
    unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right
    have hN' : N < 32#u32 := by scalar_tac
    simp only [massert, hN', ite_true, Aeneas.Std.bind_ok]
    exact externals.map _ _ _ (fun x => core.num.U32.rotate_right x N) (fun x => by
      simp only [commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right.closure.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut,
        lift, Aeneas.Std.bind_ok])

theorem kernel4 (hb : BytesSpec) : Kernel4 :=
  kernel4_of_rotate rotateRight hb

end Blake3
