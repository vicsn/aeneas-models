module
public import CommonwareCryptography.ReedSolomon.Production.ViewOps
public import CommonwareCryptography.ReedSolomon.Production.Mul16

/-! # The byte layout of shards

A shard of an even number `B` of bytes holds `B / 2` elements: `byteElem` reads element `k`. In the
work buffer a shard fills whole chunks, and a partial last chunk of `2 * n` bytes keeps its `n` low
bytes at 0 and its `n` high bytes at 32 (`insert`), until `undo_last_chunk_encoding` moves the high bytes
next to the low bytes. This file says so for `Shards`, on which both work buffers run: `insert.lanes`
turns the elements of the bytes into lanes, `undo.lanes` turns lanes into the elements of bytes.
Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-- Production's owned shards. -/
abbrev Shards := engine.shards.Shards

/-- The view of all shards. -/
def sview (s : Shards) : View :=
  { shard_count := s.shard_count, shard_chunk_count := s.shard_chunk_count, data := s.data.slice }

/-- Element `k` of the bytes of a shard: what `codec::shard_element` returns. -/
def byteElem (b : List Std.U8) (k : Nat) : Std.U16 :=
  pair b[k / 32 * 64 + k % 32]!
    b[k / 32 * 64 + (if b.length - k / 32 * 64 < 64 then (b.length - k / 32 * 64) / 2 else 32) +
      k % 32]!

/-- The chunks of shard `i`. -/
def shardChunks (v : View) (i : Nat) : List Chunk :=
  (v.data.val.drop (i * v.shard_chunk_count.val)).take v.shard_chunk_count.val

/-- The bytes of a list of chunks. -/
def flat (d : List Chunk) : List Std.U8 := d.flatMap (fun a => a.val)

/-- The first `B` bytes of shard `i`. -/
def shardBytes (v : View) (i B : Nat) : List Std.U8 := (flat (shardChunks v i)).take B

/-! ## Bytes of chunks -/

theorem flat_length (d : List Chunk) : (flat d).length = 64 * d.length := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have : a.val.length = 64 := by simp
    unfold flat at *
    rw [List.flatMap_cons, List.length_append, ih, this, List.length_cons]
    omega

theorem flat_get (d : List Chunk) (q : Nat) (h : q < 64 * d.length) :
    (flat d)[q]! = (d[q / 64]!).val[q % 64]! := by
  induction d generalizing q with
  | nil => simp at h
  | cons a d ih =>
    have ha : a.val.length = 64 := by simp
    rw [List.length_cons] at h
    unfold flat at *
    rw [List.flatMap_cons, get_append, ha]
    by_cases hq : q < 64
    · rw [ite_eq_left hq, show q / 64 = 0 by omega, show q % 64 = q by omega]
      rfl
    · rw [ite_eq_right hq, ih _ (by omega), show q / 64 = (q - 64) / 64 + 1 by omega,
        show (q - 64) % 64 = q % 64 by omega]
      rfl

theorem shardChunks_length (v : View) (i : Nat) (hv : WF v) (hi : i < v.shard_count.val) :
    (shardChunks v i).length = v.shard_chunk_count.val := by
  have := shard_end i _ v.shard_chunk_count.val hi
  unfold WF at hv
  unfold shardChunks
  rw [List.length_take, List.length_drop, hv]
  omega

theorem shardChunks_get (v : View) (i c : Nat) (hc : c < v.shard_chunk_count.val) :
    (shardChunks v i)[c]! = v.data.val[i * v.shard_chunk_count.val + c]! := by
  unfold shardChunks
  rw [get_take, ite_eq_left hc, get_drop]

theorem laneV_chunks (v : View) (k i : Nat) (hk : k < lanes v) :
    laneV v k i = elemAt (shardChunks v i) k := by
  unfold elemAt laneV laneAt
  rw [shardChunks_get _ _ _ (div_lt_lanes hk)]

theorem IsShard.chunks {v : View} {i : Nat} {s : Slice Chunk} (h : IsShard v i s) (hv : WF v)
    (hi : i < v.shard_count.val) : s.val = shardChunks v i := by
  apply list_ext! _ _ (by rw [shardChunks_length v i hv hi, h.1])
  intro q hq
  rw [h.1] at hq
  rw [h.2 q hq, shardChunks_get _ _ _ hq]

/-- The chunks of the shards after a write of one shard. -/
theorem shardChunks_put (v : View) (i : Nat) (s : Slice Chunk) (hv : WF v)
    (hi : i < v.shard_count.val) (hs : s.val.length = v.shard_chunk_count.val) (j : Nat)
    (hj : j < v.shard_count.val) :
    shardChunks (put v i s) j = if j = i then s.val else shardChunks v j := by
  have hl : (shardChunks (put v i s) j).length = v.shard_chunk_count.val :=
    shardChunks_length _ j ((put_upd v i s).wf hv) hj
  apply list_ext!
  · rw [hl]
    split
    · exact hs.symm
    · exact (shardChunks_length v j hv hj).symm
  · intro q hq
    rw [hl] at hq
    have he := shard_end i _ v.shard_chunk_count.val hi
    unfold WF at hv
    rw [shardChunks_get (put v i s) _ _ hq, put_data,
      show (put v i s).shard_chunk_count = v.shard_chunk_count from rfl,
      get_setSlice _ _ _ _ (by rw [hs, hv]; exact he), hs]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right h, shardChunks_get _ _ _ hq, ite_eq_right]
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have := shard_lt j i v.shard_chunk_count.val h
        omega
      · have := shard_lt i j v.shard_chunk_count.val h
        omega

theorem shardBytes_length (v : View) (i B : Nat) (hv : WF v) (hi : i < v.shard_count.val)
    (hB : B ≤ 64 * v.shard_chunk_count.val) : (shardBytes v i B).length = B := by
  unfold shardBytes
  rw [List.length_take, flat_length, shardChunks_length v i hv hi]
  omega

theorem shardBytes_get (v : View) (i B q : Nat) (hv : WF v) (hi : i < v.shard_count.val)
    (hB : B ≤ 64 * v.shard_chunk_count.val) (hq : q < B) :
    (shardBytes v i B)[q]! = ((shardChunks v i)[q / 64]!).val[q % 64]! := by
  unfold shardBytes
  rw [get_take, ite_eq_left hq, flat_get _ _ (by rw [shardChunks_length v i hv hi]; omega)]

/-! ## Elements of bytes -/

/-- Two shards of the same even number of bytes with the same elements are equal. -/
theorem byteElem_ext (a b : List Std.U8) (hl : a.length = b.length) (he : a.length % 2 = 0)
    (h : ∀ k < a.length / 2, byteElem a k = byteElem b k) : a = b := by
  have pinj : ∀ x y z w : Std.U8, pair x y = pair z w → x = z ∧ y = w := by
    intro x y z w h
    have h' := congrArg UScalar.val h
    rw [pair_val, pair_val] at h'
    have h1 : x.val < 256 := by scalar_tac
    have h2 : z.val < 256 := by scalar_tac
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  apply list_ext! _ _ hl
  intro q hq
  -- The element that holds byte q, as the low or the high byte.
  by_cases hw : a.length - q / 64 * 64 < 64
  · by_cases hlo : q % 64 < (a.length - q / 64 * 64) / 2
    · have e := h (q / 64 * 32 + q % 64) (by omega)
      unfold byteElem at e
      rw [show (q / 64 * 32 + q % 64) / 32 = q / 64 by omega,
        show (q / 64 * 32 + q % 64) % 32 = q % 64 by omega] at e
      have := (pinj _ _ _ _ e).1
      rwa [show q / 64 * 64 + q % 64 = q by omega] at this
    · have e := h (q / 64 * 32 + (q % 64 - (a.length - q / 64 * 64) / 2)) (by omega)
      unfold byteElem at e
      rw [show (q / 64 * 32 + (q % 64 - (a.length - q / 64 * 64) / 2)) / 32 = q / 64 by omega,
        show (q / 64 * 32 + (q % 64 - (a.length - q / 64 * 64) / 2)) % 32 =
          q % 64 - (a.length - q / 64 * 64) / 2 by omega, ← hl, ite_eq_left hw] at e
      have := (pinj _ _ _ _ e).2
      rwa [show q / 64 * 64 + (a.length - q / 64 * 64) / 2 +
        (q % 64 - (a.length - q / 64 * 64) / 2) = q by omega] at this
  · by_cases hlo : q % 64 < 32
    · have e := h (q / 64 * 32 + q % 64) (by omega)
      unfold byteElem at e
      rw [show (q / 64 * 32 + q % 64) / 32 = q / 64 by omega,
        show (q / 64 * 32 + q % 64) % 32 = q % 64 by omega] at e
      have := (pinj _ _ _ _ e).1
      rwa [show q / 64 * 64 + q % 64 = q by omega] at this
    · have e := h (q / 64 * 32 + (q % 64 - 32)) (by omega)
      unfold byteElem at e
      rw [show (q / 64 * 32 + (q % 64 - 32)) / 32 = q / 64 by omega,
        show (q / 64 * 32 + (q % 64 - 32)) % 32 = q % 64 - 32 by omega, ← hl,
        ite_eq_right hw] at e
      have := (pinj _ _ _ _ e).2
      rwa [show q / 64 * 64 + 32 + (q % 64 - 32) = q by omega] at this

/-- The element of a low byte and a high byte. -/
theorem join_bytes (lo hi : Std.U8) : ((do
    let i7 ← lift (UScalar.cast .U16 lo)
    let i8 ← lift (UScalar.cast .U16 hi)
    let i9 ← i8 <<< 8#i32
    .ok (i7 ||| i9)) : RustM Std.U16) ⦃ r => r = pair lo hi ⦄ := by
  have h1 : lo.val < 256 := by scalar_tac
  have h2 : hi.val < 256 := by scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9, _⟩
  have e7 : i7.val = lo.val := by rw [h7, U8.cast_U16_val_eq]
  have e8 : i8.val = hi.val := by rw [h8, U8.cast_U16_val_eq]
  have e9 : i9.val = hi.val <<< 8 := by
    rw [h9, e8]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    have : U16.size = 65536 := by scalar_tac
    rw [this]
    simp only [Nat.reducePow]
    omega
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, e7, e9, chunk.or_bytes _ _ h1, pair_val]

/-- `codec::shard_element` reads `byteElem`. -/
theorem shard_element_ok (s : Slice Std.U8) (k : Std.Usize) (he : s.val.length % 2 = 0)
    (hk : k.val < s.val.length / 2) :
    lawful.environment.codec.shard_element s k = .ok (byteElem s.val k.val) := by
  apply ok_of_spec
  have hm := s.property
  unfold lawful.environment.codec.shard_element
  simp only [engine.SHARD_CHUNK_BYTES]
  step as ⟨i, hi⟩
  have hi' : i.val = 32 := by simpa using hi
  step as ⟨i1, hi1⟩
  rw [hi'] at hi1
  step as ⟨start, hs⟩
  have hs' : start.val = k.val / 32 * 64 := by rw [hs, hi1]
  step as ⟨i2, hi2⟩
  rw [hi'] at hi2
  step as ⟨left, hleft⟩
  have hleft' : left.val = s.val.length - k.val / 32 * 64 := by rw [← hs']; scalar_tac
  have hhalf : (if left < 64#usize then (left / 2#usize : RustM Std.Usize) else .ok i) ⦃ half =>
      half.val = if s.val.length - k.val / 32 * 64 < 64
        then (s.val.length - k.val / 32 * 64) / 2 else 32 ⦄ := by
    split
    · have : left.val < 64 := by scalar_tac
      step as ⟨h, hh⟩
      rw [ite_eq_left (by omega), hh, hleft']
    · have : ¬ left.val < 64 := by scalar_tac
      simp only [WP.spec_ok]
      rw [ite_eq_right (by omega), hi']
  step with hhalf as ⟨half, hh⟩
  have hb : k.val / 32 * 64 + half.val + k.val % 32 < s.val.length := by
    rw [hh]
    split <;> omega
  step as ⟨i4, hi4⟩
  step with Slice.index_usize_spec s i4 (by show i4.val < s.val.length; omega) as ⟨low, hlow⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with Slice.index_usize_spec s i6 (by show i6.val < s.val.length; omega) as ⟨high, hhigh⟩
  have e1 : low = s.val[k.val / 32 * 64 + k.val % 32]! := by
    rw [hlow, ← getElem!_pos s.val i4.val (by omega), hi4, hs', hi2]
  have e2 : high = s.val[k.val / 32 * 64 + half.val + k.val % 32]! := by
    rw [hhigh, ← getElem!_pos s.val i6.val (by omega), hi6, hi5, hs', hi2]
  unfold byteElem
  rw [← hh, ← e1, ← e2]
  exact join_bytes low high

/-- Chunks that hold the bytes `b` in the layout of the work buffer hold the elements of `b`. -/
theorem elemAt_bytes (d : List Chunk) (b : List Std.U8) (k : Nat) (he : b.length % 2 = 0)
    (hk : k < b.length / 2)
    (h1 : ∀ c < b.length / 64, ∀ j < 64, (d[c]!).val[j]! = b[c * 64 + j]!)
    (h2 : ∀ j < b.length % 64 / 2, (d[b.length / 64]!).val[j]! = b[b.length / 64 * 64 + j]! ∧
      (d[b.length / 64]!).val[j + 32]! = b[b.length / 64 * 64 + b.length % 64 / 2 + j]!) :
    elemAt d k = byteElem b k := by
  unfold elemAt byteElem
  rw [elemU_eq]
  by_cases hc : k / 32 < b.length / 64
  · rw [h1 _ hc _ (by omega), h1 _ hc _ (by omega), ite_eq_right (by omega)]
    congr 1
    exact get_congr _ (by omega)
  · have hc' : k / 32 = b.length / 64 := by omega
    obtain ⟨e1, e2⟩ := h2 (k % 32) (by omega)
    rw [hc', e1, e2, ite_eq_left (by omega)]
    congr 1
    exact get_congr _ (by omega)

/-- Bytes `b` read from chunks after the high bytes of the last chunk have moved. -/
theorem byteElem_chunks (d : List Chunk) (b : List Std.U8) (k : Nat) (he : b.length % 2 = 0)
    (hk : k < b.length / 2)
    (h1 : ∀ q < b.length / 64 * 64, b[q]! = (d[q / 64]!).val[q % 64]!)
    (h2 : ∀ j < b.length % 64 / 2, b[b.length / 64 * 64 + j]! = (d[b.length / 64]!).val[j]! ∧
      b[b.length / 64 * 64 + b.length % 64 / 2 + j]! = (d[b.length / 64]!).val[j + 32]!) :
    byteElem b k = elemAt d k := by
  symm
  apply elemAt_bytes d b k he hk
  · intro c hc j hj
    rw [h1 _ (by omega), show (c * 64 + j) / 64 = c by omega, show (c * 64 + j) % 64 = j by omega]
  · intro j hj
    obtain ⟨e1, e2⟩ := h2 j hj
    exact ⟨e1.symm, e2.symm⟩

/-! ## Arithmetic -/

theorem div_ok (x y : Std.Usize) (h : y.val ≠ 0) :
    ∃ z : Std.Usize, (x / y : RustM Std.Usize) = .ok z ∧ z.val = x.val / y.val :=
  exists_of_spec (Usize.div_spec x h)

theorem rem_ok (x y : Std.Usize) (h : y.val ≠ 0) :
    ∃ z : Std.Usize, (x % y : RustM Std.Usize) = .ok z ∧ z.val = x.val % y.val :=
  exists_of_spec (Usize.rem_spec x h)

/-! ## Slices of bytes -/

theorem split_at_ok (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ a b, core.slice.Slice.split_at s n = .ok (a, b) ∧ a.val = s.val.take n.val ∧
      b.val = s.val.drop n.val := by
  obtain ⟨⟨a, b⟩, e, _, _, h3, h4⟩ := exists_of_spec (core.slice.Slice.split_at.spec s n h)
  exact ⟨a, b, e, h3, h4⟩

theorem split_at_mut_bytes (d : Slice Std.U8) (m : Std.Usize) (h : m.val ≤ d.val.length) :
    ∃ a b back, core.slice.Slice.split_at_mut d m = .ok ((a, b), back) ∧
      a.val = d.val.take m.val ∧ b.val = d.val.drop m.val ∧
      ∀ a' b' : Slice Std.U8, a'.val.length = m.val → b'.val.length = d.val.length - m.val →
        (back (a', b')).val = a'.val ++ b'.val := by
  obtain ⟨⟨⟨a, b⟩, back⟩, e, h1, h2, h3, h4, h5⟩ := exists_of_spec
    (core.slice.Slice.split_at_mut.spec d m h)
  exact ⟨a, b, back, e, h3, h4, fun a' b' p q => (h5 a' b' p q).1⟩

/-- `d[..b].copy_from_slice(s)` for the `b` bytes `s`. -/
theorem copy_prefix (d s : Slice Std.U8) (h : s.val.length ≤ d.val.length) :
    ∃ x back, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d { «end» := Slice.len s } =
        .ok (x, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 x s = .ok s ∧
      (back s).val = d.val.setSlice! 0 s.val := by
  have hl : (Slice.len s).val = s.val.length := by simp
  obtain ⟨⟨x, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := Slice.len s } d (by show (Slice.len s).val ≤ _; rw [hl]; exact h))
  refine ⟨x, back, e, ?_, q3 s⟩
  apply ok_of_spec
  apply core.slice.Slice.copy_from_slice.step_spec
  rw [q2]
  exact hl

/-- `as_flattened_mut`: the bytes of the chunks, and the chunks of other bytes. -/
theorem as_flattened_mut_ok (s : Slice Chunk) (h : 64 * s.val.length ≤ Usize.max) :
    ∃ f back, core.slice.SliceArray.as_flattened_mut s = .ok (f, back) ∧ f.val = flat s.val ∧
      ∀ t : Slice Std.U8, t.val.length = 64 * s.val.length →
        (back t).val.length = s.val.length ∧
        ∀ c < s.val.length, ∀ j < 64, ((back t).val[c]!).val[j]! = t.val[c * 64 + j]! := by
  have hf : (core.slice.SliceArray.flatten s).length ≤ Usize.max := by
    show (flat s.val).length ≤ _
    rw [flat_length]
    exact h
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  rw [dite_eq_left hf]
  simp only [Std.bind_ok]
  refine ⟨_, _, rfl, by rw [Slice.from_val]; rfl, fun t ht => ?_⟩
  have hl : (core.slice.SliceArray.unflatten s t).val.length = s.val.length := by
    unfold core.slice.SliceArray.unflatten
    rw [Slice.from_val, List.length_mapIdx]
  refine ⟨hl, fun c hc j hj => ?_⟩
  have h64 : (64#usize : Std.Usize).val = 64 := rfl
  have hv : (core.slice.SliceArray.unflatten s t).val[c]!.val = (t.val.drop (c * 64)).take 64 := by
    have hlen : ((t.val.drop (c * (64#usize : Std.Usize).val)).take
        (64#usize : Std.Usize).val).length = (64#usize : Std.Usize).val := by
      rw [h64, List.length_take, List.length_drop, ht]
      omega
    unfold core.slice.SliceArray.unflatten
    rw [Slice.from_val, getElem!_pos _ c (by rw [List.length_mapIdx]; exact hc),
      List.getElem_mapIdx, dite_eq_left hlen, Array.from_val]
    rfl
  rw [hv, get_take, ite_eq_left hj, get_drop]

theorem slice_index_mut_ok (s : Slice Chunk) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_mut_usize s i = .ok (s.val[i.val]!, s.set i) := by
  obtain ⟨⟨x, b⟩, e, h1, h2⟩ := exists_of_spec (Slice.index_mut_usize_spec s i h)
  rw [e, h1, h2, getElem!_pos s.val i.val h]

theorem chunk_set_get (s : Slice Chunk) (i : Std.Usize) (x : Chunk) (j : Nat)
    (hi : i.val < s.val.length) : (s.set i x).val[j]! = if j = i.val then x else s.val[j]! := by
  rw [Slice.set_val_eq]
  by_cases h : j = i.val
  · subst h; simp [hi]
  · simp [h]

/-! ## Owned shards -/

/-- `Shards::resize` on `Shards::new()`: zero chunks. -/
theorem resize_new_ok (n w : Std.Usize) (h : n.val * w.val ≤ Usize.max) :
    ∃ s0 s : Shards, engine.shards.Shards.new = .ok s0 ∧
      engine.shards.Shards.resize s0 n w = .ok s ∧
      s.shard_count = n ∧ s.shard_chunk_count = w ∧ WF (sview s) ∧
      ∀ k < 32 * w.val, ∀ i < n.val, laneV (sview s) k i = 0#u16 := by
  obtain ⟨m, hm, hmv⟩ := mul_ok n w h
  obtain ⟨d, hd, hdv⟩ := exists_of_spec (alloc.vec.Vec.resize_spec
    (core.clone.CloneArray 64#usize core.clone.CloneU8)
    (alloc.vec.Vec.new Chunk) m zeroChunk (clone_array_eq _ (fun _ => rfl) zeroChunk))
  have hr : d.val = List.replicate (n.val * w.val) zeroChunk := by
    rw [hdv, hmv]
    rw [List.resize_eq]
    simp
  refine ⟨_, { shard_count := n, shard_chunk_count := w, data := d }, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · unfold engine.shards.Shards.resize
    simp only [hm, Std.bind_ok]
    have hd' : alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8)
      (alloc.vec.Vec.new Chunk) m (Array.repeat 64#usize 0#u8) = .ok d := hd
    rw [hd']
    simp only [Std.bind_ok]
  · show d.val.length = _
    rw [hr, List.length_replicate]
    rfl
  · intro k hk i hi
    show elemU (d.val[i * w.val + k / 32]!) (k % 32) = _
    have := shard_end i n.val w.val hi
    rw [hr, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate,
      elemU_zero _ (by omega)]

/-- `Shards::as_ref_mut`. -/
theorem as_ref_mut_ok (s : Shards) (h : WF (sview s)) :
    ∃ back, engine.shards.Shards.as_ref_mut s = .ok (sview s, back) ∧
      ∀ u : View, u.data.val.length = s.data.val.length →
        back u = { s with data := { slice := u.data } } := by
  obtain ⟨⟨v, back⟩, e, h1, h2, h3⟩ := exists_of_spec
    (new.lanes s.shard_count s.shard_chunk_count s.data.slice h)
  subst h1
  unfold engine.shards.Shards.as_ref_mut
  simp only [alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut, alloc.vec.Vec.deref_mut,
    Std.bind_ok, uncurry_apply_pair]
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  refine ⟨_, rfl, fun u hu => ?_⟩
  have h3' : back { sview s with data := u.data } = u.data := h3 _ hu
  unfold sview at h3'
  rw [h3']

/-- `&mut shards[i]`. -/
theorem shards_index_mut_ok (s : Shards) (i : Std.Usize) (hv : WF (sview s))
    (hi : i.val < s.shard_count.val) :
    ∃ d back,
      engine.shards.Shards.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut s i =
        .ok (d, back) ∧ IsShard (sview s) i.val d ∧
      ∀ d', sview (back d') = put (sview s) i.val d' := by
  have hd := s.data.slice.property
  have he := shard_end _ _ s.shard_chunk_count.val hi
  have hv' : s.data.slice.val.length = s.shard_count.val * s.shard_chunk_count.val := hv
  rw [← hv'] at he
  unfold engine.shards.Shards.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut
  obtain ⟨a, ha, hav⟩ := mul_ok i s.shard_chunk_count (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by scalar_tac)
  have e1 : i1.val * s.shard_chunk_count.val =
      i.val * s.shard_chunk_count.val + s.shard_chunk_count.val := by
    rw [hi1v, Nat.add_mul]
    simp
  obtain ⟨b, hb, hbv⟩ := mul_ok i1 s.shard_chunk_count (by omega)
  simp only [Std.bind_ok, ha, hi1, hb]
  obtain ⟨⟨d, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (alloc.vec.Vec.index_mut_Range_spec s.data { start := a, «end» := b }
      (by show a.val ≤ b.val; omega) (by show b.val ≤ s.data.slice.val.length; omega))
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have q1' : d.val = s.data.slice.val.slice a.val b.val := q1
  refine ⟨d, _, rfl, ⟨by rw [q1', slice_len _ _ _ (by omega)]; show _ = s.shard_chunk_count.val; omega,
    fun c hc => ?_⟩, fun d' => ?_⟩
  · have hc' : c < s.shard_chunk_count.val := hc
    rw [q1', get_slice _ _ _ _ (by omega) (by omega), hav]
    rfl
  · have : (back d').slice = (put (sview s) i.val d').data := by
      rw [q3]
      apply Slice.ext
      rw [put_data]
      show (Slice.setSlice! _ _ _).val = _
      rw [Slice.setSlice!_val, hav]
      rfl
    unfold sview
    dsimp only
    rw [this]
    rfl

/-- `shards[i].as_flattened()[..B]`: the first `B` bytes of shard `i`. -/
theorem shard_prefix_ok (s : Shards) (i B : Std.Usize) (hv : WF (sview s))
    (hi : i.val < s.shard_count.val) (hB : B.val ≤ 64 * s.shard_chunk_count.val)
    (hw : 64 * s.shard_chunk_count.val ≤ Usize.max) :
    ∃ d f r, engine.shards.Shards.Insts.CoreOpsIndexIndexUsizeSliceArrayU864.index s i = .ok d ∧
      core.slice.SliceArray.as_flattened d = .ok f ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) f
        { «end» := B } = .ok r ∧ r.val = shardBytes (sview s) i.val B.val := by
  have hd := s.data.slice.property
  have he := shard_end _ _ s.shard_chunk_count.val hi
  have hv' : s.data.slice.val.length = s.shard_count.val * s.shard_chunk_count.val := hv
  rw [← hv'] at he
  unfold engine.shards.Shards.Insts.CoreOpsIndexIndexUsizeSliceArrayU864.index
  obtain ⟨a, ha, hav⟩ := mul_ok i s.shard_chunk_count (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by scalar_tac)
  have e1 : i1.val * s.shard_chunk_count.val =
      i.val * s.shard_chunk_count.val + s.shard_chunk_count.val := by
    rw [hi1v, Nat.add_mul]
    simp
  obtain ⟨b, hb, hbv⟩ := mul_ok i1 s.shard_chunk_count (by omega)
  simp only [Std.bind_ok, ha, hi1, hb]
  obtain ⟨d, e, q1, q2⟩ := exists_of_spec
    (alloc.vec.Vec.index_Range_spec s.data { start := a, «end» := b }
      (by show a.val ≤ b.val; omega) (by show b.val ≤ s.data.slice.val.length; omega))
  have q1' : d.val = s.data.slice.val.slice a.val b.val := q1
  have hdc : d.val = shardChunks (sview s) i.val := by
    apply IsShard.chunks _ hv hi
    refine ⟨by rw [q1', slice_len _ _ _ (by omega)]; show _ = s.shard_chunk_count.val; omega,
      fun c hc => ?_⟩
    have hc' : c < s.shard_chunk_count.val := hc
    rw [q1', get_slice _ _ _ _ (by omega) (by omega), hav]
    rfl
  have hfl : (flat d.val).length = 64 * s.shard_chunk_count.val := by
    rw [flat_length, hdc, shardChunks_length _ _ hv hi]
    rfl
  have hf : (core.slice.SliceArray.flatten d).length ≤ Usize.max := by
    show (flat d.val).length ≤ _
    omega
  obtain ⟨r, er, r1, r2⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := B }
      (Slice.from (core.slice.SliceArray.flatten d) hf)
      (by show B.val ≤ (Slice.val _).length; rw [Slice.from_val]; show _ ≤ (flat d.val).length; omega))
  refine ⟨d, _, r, e, ?_, er, ?_⟩
  · unfold core.slice.SliceArray.as_flattened
    rw [dite_eq_left hf]
  · rw [r1, Slice.from_val, List.slice_zero_j]
    show (flat d.val).take B.val = _
    rw [hdc]
    rfl

/-- `Shards::insert`: the elements of the bytes of `shard` become entry `i` of the lanes. -/
theorem insert.lanes (s : Shards) (i : Std.Usize) (shard : Slice Std.U8) (hv : WF (sview s))
    (hi : i.val < s.shard_count.val) (he : shard.val.length % 2 = 0)
    (hB : shard.val.length ≤ 64 * s.shard_chunk_count.val)
    (hw : 64 * s.shard_chunk_count.val ≤ Usize.max) :
    ∃ s', engine.shards.Shards.insert s i shard = .ok s' ∧ Upd (sview s) (sview s') ∧
      (∀ j < s.shard_count.val, j ≠ i.val →
        shardChunks (sview s') j = shardChunks (sview s) j) ∧
      ∀ k < shard.val.length / 2, laneV (sview s') k i.val = byteElem shard.val k := by
  -- It is enough to write chunks that hold the bytes.
  have fin : ∀ d' : Slice Chunk, ∀ s' : Shards, d'.val.length = s.shard_chunk_count.val →
      sview s' = put (sview s) i.val d' →
      (∀ c < shard.val.length / 64, ∀ j < 64, (d'.val[c]!).val[j]! = shard.val[c * 64 + j]!) →
      (∀ j < shard.val.length % 64 / 2,
        (d'.val[shard.val.length / 64]!).val[j]! = shard.val[shard.val.length / 64 * 64 + j]! ∧
        (d'.val[shard.val.length / 64]!).val[j + 32]! =
          shard.val[shard.val.length / 64 * 64 + shard.val.length % 64 / 2 + j]!) →
      Upd (sview s) (sview s') ∧
      (∀ j < s.shard_count.val, j ≠ i.val →
        shardChunks (sview s') j = shardChunks (sview s) j) ∧
      ∀ k < shard.val.length / 2, laneV (sview s') k i.val = byteElem shard.val k := by
    intro d' s' hl e h1 h2
    rw [e]
    refine ⟨put_upd _ _ _, fun j hj hji => ?_, fun k hk => ?_⟩
    · rw [shardChunks_put _ _ _ hv hi hl _ hj, ite_eq_right hji]
    · rw [laneV_put _ _ _ hv hi hl k (by show k < 32 * s.shard_chunk_count.val; omega),
        ite_eq_left rfl]
      exact elemAt_bytes _ _ k he hk h1 h2
  apply exists_of_spec
  have hm := shard.property
  have hlen : (Slice.len shard).val = shard.val.length := by simp
  unfold engine.shards.Shards.insert
  simp only [engine.SHARD_CHUNK_BYTES]
  obtain ⟨r, er, hr⟩ := rem_ok (Slice.len shard) 2#usize (by decide)
  have hr0 : r = 0#usize := UScalar.eq_of_val_eq (by
    rw [hr, hlen]
    exact he)
  obtain ⟨W, eW, hW⟩ := div_ok (Slice.len shard) 64#usize (by decide)
  have hW' : W.val = shard.val.length / 64 := by rw [hW, hlen]; rfl
  obtain ⟨T, eT, hT⟩ := rem_ok (Slice.len shard) 64#usize (by decide)
  have hT' : T.val = shard.val.length % 64 := by rw [hT, hlen]; rfl
  obtain ⟨m, e1, hm1⟩ := sub_ok (Slice.len shard) T (by omega)
  have hm' : m.val = shard.val.length / 64 * 64 := by omega
  obtain ⟨a, b, e2, ha, hb⟩ := split_at_ok shard m (by omega)
  obtain ⟨d, bk, e3, hd, hbk⟩ := shards_index_mut_ok s i hv hi
  have hdl : d.val.length = s.shard_chunk_count.val := hd.1
  obtain ⟨p, bk1, e4, hp, hbk1⟩ := rangeTo_index_mut d W (by omega)
  have hpl : p.val.length = W.val := by rw [hp, List.length_take]; omega
  obtain ⟨f, bk2, e5, hf, hbk2⟩ := as_flattened_mut_ok p (by omega)
  have hal : a.val.length = 64 * p.val.length := by rw [ha, List.length_take]; omega
  have e6 : core.slice.Slice.copy_from_slice core.marker.CopyU8 f a = .ok a := by
    apply ok_of_spec
    apply core.slice.Slice.copy_from_slice.step_spec
    show f.val.length = a.val.length
    rw [hf, flat_length, hal]
  obtain ⟨g1, g2⟩ := hbk2 a hal
  have hg : (bk1 (bk2 a)).val.length = s.shard_chunk_count.val := by
    rw [hbk1, List.length_setSlice!, hdl]
  have hwhole : ∀ c < shard.val.length / 64, ∀ j < 64,
      ((bk1 (bk2 a)).val[c]!).val[j]! = shard.val[c * 64 + j]! := by
    intro c hc j hj
    rw [hbk1, get_setSlice _ _ _ _ (by omega), ite_eq_left (by omega), Nat.sub_zero,
      g2 c (by omega) j hj, ha, get_take, ite_eq_left (by omega)]
  simp only [er, eW, eT, Std.bind_ok, massert_ok _ hr0, e1, e2, e3, e4, e5, e6,
    uncurry_apply_pair]
  split
  · have hT0 : 0 < T.val := by scalar_tac
    obtain ⟨n, en, hn'⟩ := div_ok T 2#usize (by decide)
    have hn : n.val = T.val / 2 := hn'
    have hbl : b.val.length = T.val := by rw [hb, List.length_drop]; omega
    obtain ⟨lo, hi', e7, hlo, hhi⟩ := split_at_ok b n (by omega)
    have hlol : lo.val.length = n.val := by rw [hlo, List.length_take]; omega
    have hhil : hi'.val.length = n.val := by rw [hhi, List.length_drop]; omega
    have hWlt : W.val < (bk1 (bk2 a)).val.length := by omega
    have e8 := slice_index_mut_ok (bk1 (bk2 a)) W hWlt
    generalize hch : (bk1 (bk2 a)).val[W.val]! = ch at e8
    have hcl : ch.val.length = 64 := by simp
    obtain ⟨h32, e32, hh32⟩ := div_ok 64#usize 2#usize (by decide)
    have hh : h32.val = 32 := hh32
    have hcs : (Array.to_slice ch).val.length = 64 := by rw [chunk_slice_val, hcl]
    obtain ⟨dl, dh, bk3, e9, hdl', hdh', hbk3⟩ := split_at_mut_bytes (Array.to_slice ch) h32
      (by omega)
    have hdll : dl.val.length = 32 := by rw [hdl', List.length_take]; omega
    have hdhl : dh.val.length = 32 := by rw [hdh', List.length_drop]; omega
    obtain ⟨x1, bk4, f1, f2, f3⟩ := copy_prefix dl lo (by omega)
    obtain ⟨x2, bk5, f4, f5, f6⟩ := copy_prefix dh hi' (by omega)
    simp only [en, e7, e8, lift, Array.to_slice_mut, e32, e9, f1, f2, f4, f5, Std.bind_ok,
      uncurry_apply_pair, WP.spec_ok]
    have hv9 := hbk3 (bk4 lo) (bk5 hi') (by rw [f3, List.length_setSlice!]; omega)
      (by rw [f6, List.length_setSlice!]; omega)
    have hv9l : (bk3 (bk4 lo, bk5 hi')).val.length = 64 := by
      rw [hv9, List.length_append, f3, f6, List.length_setSlice!, List.length_setSlice!]
      omega
    have hnew : (Array.from_slice ch (bk3 (bk4 lo, bk5 hi'))).val =
        dl.val.setSlice! 0 lo.val ++ dh.val.setSlice! 0 hi'.val := by
      rw [Array.from_slice_val _ _ hv9l, hv9, f3, f6]
    apply fin ((bk1 (bk2 a)).set W (Array.from_slice ch (bk3 (bk4 lo, bk5 hi'))))
    · rw [Slice.set_val_eq, List.length_set, hg]
    · exact hbk _
    · intro c hc j hj
      rw [chunk_set_get _ _ _ _ hWlt, ite_eq_right (by omega)]
      exact hwhole c hc j hj
    · intro j hj
      rw [chunk_set_get _ _ _ _ hWlt, ite_eq_left hW'.symm, hnew, get_append, get_append,
        List.length_setSlice!, ite_eq_left (by omega), ite_eq_right (by omega),
        get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), hlo, hhi, get_take,
        ite_eq_left (by omega), get_drop, hb, get_drop, get_drop]
      exact ⟨get_congr _ (by omega), get_congr _ (by omega)⟩
  · have hT0 : T.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    apply fin (bk1 (bk2 a)) _ hg (hbk _) hwhole
    intro j hj
    omega

/-! ## Undoing the encoding of the last chunk -/

/-- A chunk whose `n` high bytes have moved next to its `n` low bytes. -/
def undoChunk (n : Nat) (c : Chunk) : Chunk :=
  .from (c.val.setSlice! n ((c.val.drop 32).take n)) (by simp)

theorem undoChunk_get (n : Nat) (c : Chunk) (hn : n ≤ 32) (j : Nat) (hj : j < n) :
    (undoChunk n c).val[j]! = c.val[j]! ∧ (undoChunk n c).val[n + j]! = c.val[j + 32]! := by
  have hl : c.val.length = 64 := by simp
  have ht : ((c.val.drop 32).take n).length = n := by
    rw [List.length_take, List.length_drop]
    omega
  unfold undoChunk
  rw [Array.from_val, get_setSlice _ _ _ _ (by omega), get_setSlice _ _ _ _ (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), get_take, ite_eq_left (by omega), get_drop]
  exact ⟨rfl, get_congr _ (by omega)⟩

theorem undo_loop (n : Nat) (s : Shards) (iter : core.ops.range.Range Std.Usize)
    (W T : Std.Usize) (hn : n = iter.end.val - iter.start.val) (hv : WF (sview s))
    (hs : iter.end.val ≤ s.shard_count.val) (hW : W.val < s.shard_chunk_count.val)
    (hT : T.val ≤ 64) :
    ∃ s', engine.shards.Shards.undo_last_chunk_encoding_loop iter s W T = .ok s' ∧
      Upd (sview s) (sview s') ∧ ∀ i < s.shard_count.val, shardChunks (sview s') i =
        if iter.start.val ≤ i ∧ i < iter.end.val
        then (shardChunks (sview s) i).set W.val
          (undoChunk (T.val / 2) (shardChunks (sview s) i)[W.val]!)
        else shardChunks (sview s) i := by
  induction n generalizing s iter with
  | zero =>
    unfold engine.shards.Shards.undo_last_chunk_encoding_loop
    rw [range_next_none iter (by omega)]
    exact ⟨s, by simp only [Std.bind_ok, uncurry_apply_pair], Upd.refl _, fun i _ => by
      rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    obtain ⟨st, hst, e⟩ := range_next_some iter (by omega)
    have hi : iter.start.val < s.shard_count.val := by omega
    obtain ⟨d, bk, e1, hd, hbk⟩ := shards_index_mut_ok s iter.start hv hi
    have hdl : d.val.length = s.shard_chunk_count.val := hd.1
    have hdc := hd.chunks hv hi
    have e2 := slice_index_mut_ok d W (by omega)
    generalize hch : d.val[W.val]! = ch at e2
    have hcl : ch.val.length = 64 := by simp
    obtain ⟨h32, e3, hh32⟩ := div_ok 64#usize 2#usize (by decide)
    have hh : h32.val = 32 := hh32
    obtain ⟨m, e4, hm'⟩ := div_ok T 2#usize (by decide)
    have hm : m.val = T.val / 2 := hm'
    obtain ⟨z, e5, hz⟩ := add_ok h32 m (by scalar_tac)
    have hcs : (Array.to_slice ch).val.length = 64 := by rw [chunk_slice_val, hcl]
    obtain ⟨c', e6, hc', hc'l⟩ := exists_of_spec (core.slice.Slice.copy_within.spec
      core.marker.CopyU8 (Array.to_slice ch) h32 z m (by omega)
      (by show z.val ≤ (Array.to_slice ch).val.length; omega)
      (by show _ ≤ (Array.to_slice ch).val.length; omega))
    have hnew : Array.from_slice ch c' = undoChunk (T.val / 2) ch := by
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by
        have : c'.val.length = (Array.to_slice ch).val.length := hc'l
        rw [this, hcs]
        rfl), hc', chunk_slice_val]
      unfold undoChunk
      rw [Array.from_val, hh, hm, show z.val - 32 = T.val / 2 by omega]
    have hsv := hbk (d.set W (undoChunk (T.val / 2) ch))
    have hdl' : (d.set W (undoChunk (T.val / 2) ch)).val.length =
        (sview s).shard_chunk_count.val := by
      rw [Slice.set_val_eq, List.length_set, hdl]
      rfl
    have u1 : Upd (sview s) (sview (bk (d.set W (undoChunk (T.val / 2) ch)))) := by
      rw [hsv]
      exact put_upd _ _ _
    have uc : (bk (d.set W (undoChunk (T.val / 2) ch))).shard_count = s.shard_count := u1.1
    have uw : (bk (d.set W (undoChunk (T.val / 2) ch))).shard_chunk_count =
      s.shard_chunk_count := u1.2.1
    obtain ⟨s', e7, u2, h2⟩ := ih (bk (d.set W (undoChunk (T.val / 2) ch)))
      { start := st, «end» := iter.end } (by dsimp only; omega) (u1.wf hv)
      (by rw [uc]; exact hs) (by rw [uw]; exact hW)
    refine ⟨s', ?_, u1.trans u2, fun i hic => ?_⟩
    · unfold engine.shards.Shards.undo_last_chunk_encoding_loop
      rw [e]
      simp only [engine.SHARD_CHUNK_BYTES, e1, e2, e3, e4, e5, e6, lift, Array.to_slice_mut,
        Std.bind_ok, uncurry_apply_pair, hnew]
      exact e7
    · rw [h2 i (by rw [uc]; exact hic), hsv, shardChunks_put _ _ _ hv hi hdl' _ hic]
      dsimp only
      by_cases h : i = iter.start.val
      · subst h
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Slice.set_val_eq,
          ← hdc, hch]
      · rw [ite_eq_right h]
        by_cases h' : iter.start.val ≤ i ∧ i < iter.end.val
        · rw [ite_eq_left h', ite_eq_left (by omega)]
        · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- `Shards::undo_last_chunk_encoding`: entry `i` of the lanes becomes the elements of the bytes of
shard `i`, for the shards of the range. The others do not change. -/
theorem undo.lanes (s : Shards) (B start stop : Std.Usize) (hv : WF (sview s))
    (hs : stop.val ≤ s.shard_count.val) (he : B.val % 2 = 0)
    (hB : B.val ≤ 64 * s.shard_chunk_count.val) :
    ∃ s', engine.shards.Shards.undo_last_chunk_encoding s B { start := start, «end» := stop } =
        .ok s' ∧ Upd (sview s) (sview s') ∧
      (∀ i < s.shard_count.val, ¬ (start.val ≤ i ∧ i < stop.val) →
        shardChunks (sview s') i = shardChunks (sview s) i) ∧
      ∀ i, start.val ≤ i → i < stop.val → ∀ k < B.val / 2,
        byteElem (shardBytes (sview s') i B.val) k = laneV (sview s) k i := by
  obtain ⟨W, e1, hW'⟩ := div_ok B 64#usize (by decide)
  have hW : W.val = B.val / 64 := hW'
  obtain ⟨T, e2, hT'⟩ := rem_ok B 64#usize (by decide)
  have hT : T.val = B.val % 64 := hT'
  unfold engine.shards.Shards.undo_last_chunk_encoding
  simp only [engine.SHARD_CHUNK_BYTES, e1, e2, Std.bind_ok]
  by_cases h0 : T.val = 0
  · rw [ite_eq_left (UScalar.eq_of_val_eq h0)]
    refine ⟨s, rfl, Upd.refl _, fun _ _ _ => rfl, fun i _ hi k hk => ?_⟩
    have hic : i < (sview s).shard_count.val := by show i < s.shard_count.val; omega
    have hbl := shardBytes_length (sview s) i B.val hv hic hB
    rw [laneV_chunks _ _ _ (by show k < 32 * s.shard_chunk_count.val; omega)]
    apply byteElem_chunks _ _ k (by rw [hbl]; exact he) (by rw [hbl]; exact hk)
    · intro q hq
      rw [hbl] at hq
      exact shardBytes_get _ _ _ _ hv hic hB (by omega)
    · intro j hj
      rw [hbl] at hj
      omega
  · rw [ite_eq_right (fun h => h0 (by rw [h]; rfl))]
    obtain ⟨s', e3, u, h⟩ := undo_loop _ s { start := start, «end» := stop } W T rfl hv hs
      (by omega) (by omega)
    refine ⟨s', e3, u, fun i hi hn => by rw [h i hi, ite_eq_right hn], fun i h1 h2 k hk => ?_⟩
    have hic : i < s.shard_count.val := by omega
    have hic' : i < (sview s').shard_count.val := by rw [u.1]; exact hic
    have hB' : B.val ≤ 64 * (sview s').shard_chunk_count.val := by rw [u.2.1]; exact hB
    have hbl := shardBytes_length (sview s') i B.val (u.wf hv) hic' hB'
    have hcl := shardChunks_length (sview s) i hv hic
    have hcl' : (shardChunks (sview s) i).length = s.shard_chunk_count.val := hcl
    have hci := h i hic
    rw [ite_eq_left ⟨h1, h2⟩] at hci
    rw [laneV_chunks _ _ _ (by show k < 32 * s.shard_chunk_count.val; omega)]
    have hset : ∀ (x : Chunk) (c : Nat), ((shardChunks (sview s) i).set W.val x)[c]! =
        if c = W.val then x else (shardChunks (sview s) i)[c]! := by
      intro x c
      by_cases hc : c = W.val
      · subst hc
        rw [ite_eq_left rfl, getElem!_pos _ _ (by rw [List.length_set]; omega),
          List.getElem_set_self]
      · rw [ite_eq_right hc]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc)]
    apply byteElem_chunks _ _ k (by rw [hbl]; exact he) (by rw [hbl]; exact hk)
    · intro q hq
      rw [hbl] at hq
      rw [shardBytes_get _ _ _ _ (u.wf hv) hic' hB' (by omega), hci, hset,
        ite_eq_right (by omega)]
    · intro j hj
      rw [hbl] at hj ⊢
      obtain ⟨g1, g2⟩ := undoChunk_get (T.val / 2) (shardChunks (sview s) i)[W.val]! (by omega) j
        (by omega)
      rw [shardBytes_get _ _ _ _ (u.wf hv) hic' hB' (by omega),
        shardBytes_get _ _ _ _ (u.wf hv) hic' hB' (by omega), hci,
        show (B.val / 64 * 64 + j) / 64 = W.val by omega,
        show (B.val / 64 * 64 + j) % 64 = j by omega,
        show (B.val / 64 * 64 + B.val % 64 / 2 + j) / 64 = W.val by omega,
        show (B.val / 64 * 64 + B.val % 64 / 2 + j) % 64 = T.val / 2 + j by omega,
        hset, ite_eq_left rfl, g1, g2, hW]
      exact ⟨rfl, rfl⟩

end
end
end commonware_cryptography.reed_solomon.production
