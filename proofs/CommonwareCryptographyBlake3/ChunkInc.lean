import CommonwareCryptographyBlake3.ChunkOutput

/-! # The incremental state of a chunk

A `tree.ChunkState` that has absorbed the bytes of some full blocks and of a buffer: `update`
appends its input to them, and `output` is the last compression of the model.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkInc
open ChunkFold ChunkRegs ChunkSingle ChunkOutput

/-- The first flag of the block after `done`. -/
def sf (done : List U8) : U32 := if done.length = 0 then 1#u32 else 0#u32

/-- `cv` is the chaining value of a chunk after the full blocks `done`. -/
def Abs (key : Key) (ctr : U64) (flags : U32) (cv : Key) (done : List U8) : Prop :=
  (done = [] → cv = key) ∧ ∀ root t, t ≠ [] →
    foldV ctr flags root key 1#u32 (done ++ t) = foldV ctr flags root cv (sf done) t

theorem Abs.nil (key : Key) (ctr : U64) (flags : U32) : Abs key ctr flags key [] :=
  ⟨fun _ => rfl, fun root t _ => by simp [sf]⟩

theorem Abs.block {key ctr flags cv done} (h : Abs key ctr flags cv done) (a : List U8)
    (ha : a.length = 64) : Abs key ctr flags (compressV cv a ctr (flags ||| sf done)) (done ++ a) := by
  have h0 : (done ++ a).length ≠ 0 := by rw [List.length_append]; omega
  refine ⟨fun h' => absurd (by rw [h']; rfl) h0, fun root t ht => ?_⟩
  rw [List.append_assoc, h.2 root (a ++ t) (by simp [ht]), foldV_block ha ht]
  simp only [sf, h0, ite_false]

theorem start_flag_eq (st : tree.ChunkState) (done : List U8) (h : done.length = 64 * st.blocks_compressed.val) :
    tree.ChunkState.start_flag st = ok (sf done) := by
  unfold tree.ChunkState.start_flag sf
  by_cases h0 : st.blocks_compressed.val = 0
  · rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using h0)), ite_eq_left (by omega), start_eq]
  · rw [ite_eq_right (fun h' => h0 (by rw [h']; simp)), ite_eq_right (by omega)]

theorem BLOCK_LEN_eq : BLOCK_LEN = 64#usize := by simp only [global_simps]

theorem update_loop (hs : CompressScalar) (key : Key) (ctr : U64) (flags : U32) (b : Array U8 64#usize) (bl : U8) :
    ∀ (n : Nat) (cv : Key) (blocks : U8) (done : List U8) (s : Slice U8), s.val.length ≤ n →
    Abs key ctr flags cv done → done.length = 64 * blocks.val → done.length + s.val.length ≤ 1024 →
    ∃ cv' blocks' done' s', tree.ChunkState.update_loop cv ctr b bl blocks flags s = ok (cv', blocks', s') ∧
      Abs key ctr flags cv' done' ∧ done'.length = 64 * blocks'.val ∧ done ++ s.val = done' ++ s'.val ∧
      s'.val.length ≤ 64 ∧ (s.val = [] → s'.val = [] ∧ done' = done) ∧ (s.val ≠ [] → s'.val ≠ []) := by
  intro n
  induction n with
  | zero =>
    intro cv blocks done s hn ha hd hl
    refine ⟨cv, blocks, done, s, ?_, ha, hd, rfl, by omega, fun h => ⟨h, rfl⟩, id⟩
    rw [tree.ChunkState.update_loop, BLOCK_LEN_eq]
    rw [ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro cv blocks done s hn ha hd hl
    by_cases h64 : s.val.length ≤ 64
    · refine ⟨cv, blocks, done, s, ?_, ha, hd, rfl, h64, fun h => ⟨h, rfl⟩, id⟩
      rw [tree.ChunkState.update_loop, BLOCK_LEN_eq]
      rw [ite_eq_right (by scalar_tac)]
    · have htl : (s.val.take 64).length = 64 := by simp; omega
      obtain ⟨i8, h1, h2⟩ : ∃ i8 : U8, (blocks + 1#u8 : Result U8) = ok i8 ∧ i8.val = blocks.val + 1 := by
        apply exists_ok
        step as ⟨v, hv⟩
        simpa using hv
      obtain ⟨p, h3, h4⟩ : ∃ p, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
          { «end» := 64#usize } = ok p ∧ p.val = s.val.take 64 := by
        apply exists_ok
        step as ⟨v, hv⟩
        simp [hv, List.slice]
      obtain ⟨q, h5, h6⟩ : ∃ q, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
          { start := 64#usize } = ok q ∧ q.val = s.val.drop 64 := by
        apply exists_ok
        step as ⟨v, hv⟩
        simp [hv]
      obtain ⟨blk, h7, h8⟩ := try_from_eq p (by rw [h4, htl])
      have hc := hs cv blk (s.val.take 64) ctr (UScalar.cast .U32 64#usize) (flags ||| sf done)
        ⟨by omega, by rw [h7, h4, htl]; simp⟩ (by rw [htl]; simp)
      obtain ⟨cv', blocks', done', s', r1, r2, r3, r4, r5, r6, r7⟩ := ih (compressV cv (s.val.take 64) ctr (flags ||| sf done))
        i8 (done ++ s.val.take 64) q (by rw [h6]; simp; omega) (ha.block _ htl) (by rw [List.length_append]; omega)
        (by rw [h6]; simp; omega)
      refine ⟨cv', blocks', done', s', ?_, r2, r3, ?_, r5, fun h => by simp [h] at h64, fun _ => r7 ?_⟩
      · rw [tree.ChunkState.update_loop, BLOCK_LEN_eq]
        rw [ite_eq_left (by scalar_tac), h3, Std.bind_ok, h8]
        simp only [Std.bind_ok, core.result.Result.unwrap, lift]
        rw [start_flag_eq _ done hd, Std.bind_ok, hc, Std.bind_ok, h1, Std.bind_ok, h5, Std.bind_ok, r1]
      · rw [← r4, h6, List.append_assoc, List.take_append_drop]
      · rw [h6]; intro h; have := congrArg List.length h; simp at this; omega

/-- `st` has absorbed the full blocks `done` and then `buf`, which it holds. -/
structure Inv (st : tree.ChunkState) (key : Key) (ctr : U64) (flags : U32) (done buf : List U8) : Prop where
  abs : Abs key ctr flags st.cv done
  blocks : done.length = 64 * st.blocks_compressed.val
  pad : Padded st.buf buf
  len : st.buf_len.val = buf.length
  bound : done.length + buf.length ≤ 1024
  empty : buf = [] → done = []
  counter : st.chunk_counter = ctr
  flags : st.flags = flags

/-- The relation of the specification. -/
def CS (st : tree.ChunkState) (key : Key) (ctr : U64) (flags : U32) (l : List U8) : Prop :=
  ∃ done buf, l = done ++ buf ∧ Inv st key ctr flags done buf

theorem padded_nil : Padded (Array.repeat 64#usize 0#u8) [] := ⟨by simp, rfl⟩

/-- Writing `l` after the bytes `buf` of a padded block. -/
theorem Padded.write {b b' : Array U8 64#usize} {buf l : List U8} (h : Padded b buf)
    (hl : buf.length + l.length ≤ 64) (hb : b'.val = b.val.setSlice! buf.length l) : Padded b' (buf ++ l) := by
  refine ⟨by simpa using hl, ?_⟩
  rw [hb, h.2]
  have hlen : (buf ++ List.replicate (64 - buf.length) 0#u8).length = 64 := by
    rw [List.length_append, List.length_replicate]; omega
  simp only [List.setSlice!, hlen]
  rw [List.take_left' rfl, show min l.length (64 - buf.length) = l.length by omega, List.take_length,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_replicate, List.length_append]
  congr 2; omega

theorem cast8 (n : Usize) (h : n.val ≤ 64) : (UScalar.cast .U8 n).val = n.val := by
  simp [UScalar.cast_val_eq]; omega

theorem new_eq (key : Key) (ctr : U64) (flags : U32) :
    ∃ st, tree.ChunkState.new key ctr flags = ok st ∧ CS st key ctr flags [] :=
  ⟨_, rfl, [], [], rfl, Abs.nil key ctr flags, by simp, padded_nil, by simp, by simp, fun _ => rfl, rfl, rfl⟩

theorem len_eq {st key ctr flags l} (h : CS st key ctr flags l) :
    ∃ n : Usize, tree.ChunkState.len st = ok n ∧ n.val = l.length := by
  obtain ⟨done, buf, rfl, h⟩ := h
  have h1 := h.blocks; have h2 := h.len; have h3 := h.bound
  apply exists_ok
  unfold tree.ChunkState.len
  simp only [lift, Std.bind_ok, BLOCK_LEN_eq]
  have hi := core.convert.num.FromUsizeU8.from_val_eq st.blocks_compressed
  have hj := core.convert.num.FromUsizeU8.from_val_eq st.buf_len
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  simp only [List.length_append, hm, hk, hi, hj]
  omega

theorem output_eq (hc : CompressTotal) (hb : BytesSpec) (hs : CompressScalar) (hx : CompressXof)
    {st key ctr flags l} (h : CS st key ctr flags l) :
    ∃ o, tree.ChunkState.output st = ok o ∧ OutputIs o ctr (chunkV key l ctr flags) := by
  obtain ⟨done, buf, rfl, h⟩ := h
  have hf : chunkV key (done ++ buf) ctr flags =
      fun root => bytesV (compressV st.cv buf ctr (flags ||| sf done ||| 2#u32 ||| root)) := by
    funext root
    rw [chunkV_eq hc hb _ _ (by simpa using h.bound)]
    congr 1
    by_cases h0 : buf = []
    · have hd := h.empty h0
      rw [hd, h0, h.abs.1 hd, List.append_nil, foldV_short (by simp)]
      rfl
    · rw [h.abs.2 root buf h0, foldV_short h.pad.1]
  rw [hf]
  apply exists_ok
  unfold tree.ChunkState.output
  have hl := h.pad.1
  simp only [lift, Std.bind_ok, end_eq, start_flag_eq st done h.blocks]
  have hn' := (core.convert.num.FromUsizeU8.from_val_eq st.buf_len).trans h.len
  generalize core.convert.num.FromUsizeU8.from st.buf_len = n at hn'
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s1, h4⟩
  step as ⟨s2, h5⟩
  simp only [h.flags, h.counter]
  have h6 : s1.val = buf := by
    rw [h4, Array.val_to_slice, h.pad.2]
    simp [List.slice, hn']
  refine outputIs hb hs hx st.cv _ buf st.buf_len ctr _ ?_ h.len
  exact Padded.write padded_nil (by simpa using hl) (by rw [h3, h5, h6]; rfl)

theorem update_eq (hs : CompressScalar) {st key ctr flags l} (s : Slice U8) (h : CS st key ctr flags l)
    (hl : l.length + s.val.length ≤ 1024) :
    ∃ st', tree.ChunkState.update st s = ok st' ∧ CS st' key ctr flags (l ++ s.val) := by
  obtain ⟨done, buf, rfl, h⟩ := h
  have hbl := h.pad.1
  rw [List.length_append] at hl
  apply exists_ok
  unfold tree.ChunkState.update
  simp only [lift, Std.bind_ok, BLOCK_LEN_eq]
  have hn' := (core.convert.num.FromUsizeU8.from_val_eq st.buf_len).trans h.len
  generalize core.convert.num.FromUsizeU8.from st.buf_len = n at hn'
  refine WP.spec_bind (Pₘ := fun (a, a1, i1, i2, inp) => ∃ done1 buf1, Abs key ctr flags a done1 ∧
    done1.length = 64 * i2.val ∧ Padded a1 buf1 ∧ i1.val = buf1.length ∧
    done ++ buf ++ s.val = done1 ++ buf1 ++ inp.val ∧ (inp.val ≠ [] → buf1 = []) ∧
    (buf1 = [] → inp.val = [] → done1 = [])) ?_ ?_
  · by_cases hb : buf.length = 0
    · rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      have hb' := List.eq_nil_of_length_eq_zero hb
      exact ⟨done, buf, h.abs, h.blocks, h.pad, h.len, rfl, fun _ => hb', fun h' _ => h.empty h'⟩
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨want, hw⟩
      have ht : (core.cmp.impls.OrdUsize.min want (Slice.len s)).val = min (64 - buf.length) s.val.length := by
        simp [hw, hn']
      generalize core.cmp.impls.OrdUsize.min want (Slice.len s) = take at ht ⊢
      step as ⟨i7, h7⟩
      step as ⟨s1, back, h1, h2, h3⟩
      step as ⟨s2, h4, h4'⟩
      step as ⟨s3, h5⟩
      · omega
      have hcast : (UScalar.cast .U8 take).val = take.val := cast8 _ (by omega)
      have hbn := h.len
      step as ⟨i9, h9⟩
      step as ⟨rest, h10⟩
      have hs2 : s2.val = s.val.take take.val := by simp [h4, List.slice]
      have hpad : Padded (back s3) (buf ++ s.val.take take.val) :=
        Padded.write h.pad (by simp; omega) (by rw [h3, h5, hs2, hn'])
      have hi9 : i9.val = (buf ++ s.val.take take.val).length := by
        rw [h9, hcast, hbn, List.length_append, List.length_take]; omega
      rw [is_empty_eq, Std.bind_ok]
      by_cases hr : rest.val.length = 0
      · rw [ite_eq_left (by simp [hr])]
        simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
        refine ⟨done, buf ++ s.val.take take.val, h.abs, h.blocks, hpad, hi9, ?_, ?_, ?_⟩
        · rw [h10]; simp
        · intro h'; exact absurd (List.eq_nil_of_length_eq_zero hr) h'
        · intro h'; rw [List.append_eq_nil_iff] at h'; simp [h'.1] at hb
      · rw [ite_eq_right (by simp [hr])]
        have hfull : (buf ++ s.val.take take.val).length = 64 := by
          rw [h10, List.length_drop] at hr
          rw [List.length_append, List.length_take]; omega
        rw [start_flag_eq { st with buf := back s3, buf_len := i9 } done h.blocks, Std.bind_ok,
          hs st.cv (back s3) _ st.chunk_counter _ _ hpad (by rw [hfull]; simp), Std.bind_ok]
        have hb16 := h.bound
        have hbk := h.blocks
        step as ⟨i15, h15⟩
        refine ⟨done ++ (buf ++ s.val.take take.val), [], ?_, ?_, padded_nil, by simp, ?_, fun _ => rfl, ?_⟩
        · rw [h.counter, h.flags]; exact h.abs.block _ hfull
        · rw [List.length_append, hfull, h15]; omega
        · rw [h10]; simp
        · intro _ h'; rw [h'] at hr; simp at hr
  · rintro ⟨a, a1, i1, i2, inp⟩ ⟨done1, buf1, r1, r2, r3, r4, r5, r6, r7⟩
    simp only [uncurry_apply_pair]
    have hlen := congrArg List.length r5
    simp only [List.length_append] at hlen
    obtain ⟨cv', blocks', done', s', t1, t2, t3, t4, t5, t6, t7⟩ := update_loop hs key ctr flags a1 i1 inp.val.length
      a i2 done1 inp (Nat.le_refl _) r1 r2 (by omega)
    rw [h.counter, h.flags, t1]
    have hlen' := congrArg List.length t4
    simp only [List.length_append] at hlen'
    simp only [Std.bind_ok, uncurry_apply_pair, is_empty_eq]
    by_cases hz : inp.val = []
    · obtain ⟨t8, t9⟩ := t6 hz
      rw [ite_eq_left (by simp [t8]), WP.spec_ok]
      subst t9
      refine ⟨done', buf1, by rw [r5, hz, List.append_nil], t2, t3, r3, r4, by rw [hz] at hlen; simp at hlen; omega, fun h' => r7 h' hz, rfl, rfl⟩
    · have t8 := t7 hz
      have hb1 := r6 hz
      subst hb1
      rw [ite_eq_right (by simpa using t8)]
      step as ⟨s1, back, h1, h2, h3⟩
      step as ⟨s2, h4⟩
      refine ⟨done', s'.val, by rw [r5, List.append_nil, t4], t2, t3, ?_, ?_, ?_, fun h' => absurd h' t8, rfl, rfl⟩
      · exact Padded.write (buf := []) r3 (by rw [List.length_nil, Nat.zero_add]; exact t5) (by simp only [h3, h4]; rfl)
      · exact cast8 _ t5
      · simp at hlen; omega

theorem spec (hc : CompressTotal) (hb : BytesSpec) (hs : CompressScalar) (hx : CompressXof) :
    ChunkStateSpec CS where
  new := new_eq
  bound := by
    rintro st key ctr flags l ⟨done, buf, rfl, h⟩
    exact ⟨by rw [List.length_append]; exact h.bound, h.counter, h.flags⟩
  move := by
    rintro st key ctr flags ctr' ⟨done, buf, h0, h⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0.symm
    refine ⟨[], [], rfl, ?_, h.blocks, h.pad, h.len, h.bound, h.empty, rfl, h.flags⟩
    rw [show st.cv = key from h.abs.1 rfl]
    exact Abs.nil key ctr' flags
  len := len_eq
  update := update_eq hs
  output := output_eq hc hb hs hx

end ChunkInc
end Blake3
