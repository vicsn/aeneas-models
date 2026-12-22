import CommonwareCryptographyBlake3.Gen.Funs

/-! # What the proofs about BLAKE3 compute, and what each file proves

Total functions for the values that the extracted definition of BLAKE3
(`cryptography/blake3/src/formal/environment/model.rs`) returns, and the statement of each step
between production and that definition. A file of this library proves each statement; the files
that use it take it as a hypothesis, and `Claims.lean` puts them together. Checked; nothing here is
trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

/-- The scalar backend, on which `dispatch` runs every operation in the extraction. -/
noncomputable abbrev SI :=
  commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816

abbrev Key := Array U32 8#usize
abbrev Cv := Array U8 32#usize

/-- The value a computation returns, if it returns. -/
noncomputable def valOf {α : Type} [Inhabited α] (x : Result α) : α :=
  open Classical in if h : ∃ v, x = ok v then h.choose else default

@[simp] theorem valOf_ok {α : Type} [Inhabited α] (v : α) : valOf (ok v) = v := by
  have h : ∃ w, (ok v : Result α) = ok w := ⟨v, rfl⟩
  unfold valOf
  rw [dite_eq_left h]
  have h' : (ok v : Result α) = ok h.choose := h.choose_spec
  rw [Result.ok.injEq] at h'
  exact h'.symm

theorem eq_ok_valOf {α : Type} [Inhabited α] {x : Result α} (h : ∃ v, x = ok v) :
    x = ok (valOf x) := by
  obtain ⟨v, rfl⟩ := h; simp

/-- The slice of the elements of a list whose length fits in `usize`. -/
def sl {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)

@[simp] theorem sl_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) : (sl l).val = l := by
  simp [sl, h]

@[simp] theorem sl_of_slice {α : Type} (s : Slice α) : sl s.val = s := by
  simp [sl]

/-- The compression function of the model. -/
noncomputable def compressV (cv : Key) (block : List U8) (ctr : U64) (flags : U32) : Key :=
  valOf (formal.environment.model.compress cv (sl block) ctr flags)

/-- The little-endian bytes of words. -/
def wordsBytes (l : List U32) : List U8 := l.flatMap fun w => (core.num.U32.to_le_bytes w).val

/-- The bytes of a chaining value. -/
noncomputable def bytesV (cv : Key) : Cv := valOf (formal.environment.model.cv_bytes cv)

/-- A leaf of the model. -/
noncomputable def chunkV (key : Key) (l : List U8) (ctr : U64) (flags root : U32) : Cv :=
  valOf (formal.environment.model.chunk key (sl l) ctr flags root)

/-- An inner node of the model. -/
noncomputable def parentV (key : Key) (l r : Cv) (flags root : U32) : Cv :=
  valOf (formal.environment.model.parent key l r flags root)

/-- The tree of the model. -/
noncomputable def treeV (key : Key) (l : List U8) (ctr : U64) (flags root : U32) : Cv :=
  valOf (formal.environment.model.tree key (sl l) ctr flags root)

/-- The root flag that production passes for `is_root`. -/
def rootFlag (b : Bool) : U32 := if b then 8#u32 else 0#u32

/-- `b` holds the bytes `l`, then zeros. -/
def Padded (b : Array U8 64#usize) (l : List U8) : Prop :=
  l.length ≤ 64 ∧ b.val = l ++ List.replicate (64 - l.length) 0#u8

/-! ## Compress.lean -/

/-- The model's compression function returns on every block. -/
def CompressTotal : Prop := ∀ (cv : Key) (s : Slice U8) (ctr : U64) (flags : U32),
  s.val.length ≤ 64 →
  formal.environment.model.compress cv s ctr flags = ok (compressV cv s.val ctr flags)

/-- The bytes of words: the model's, production's, and those of its key words. -/
structure BytesSpec : Prop where
  model : ∀ cv : Key, formal.environment.model.cv_bytes cv = ok (bytesV cv)
  val : ∀ cv : Key, (bytesV cv).val = wordsBytes cv.val
  prod : ∀ cv : Key, compress.le_bytes_from_words_32 cv = ok (bytesV cv)
  key : ∀ k : Cv, ∃ w, compress.words_from_le_bytes_32 k = ok w ∧
    formal.environment.model.key_words k = ok w
  store : ∀ (w : Array U32 4#usize) (s : Slice U8), s.val.length = 16 →
    ∃ s' : Slice U8, SI.u32x4_store_le () w s = ok s' ∧ s'.val = wordsBytes w.val

/-- The scalar compression. -/
def CompressScalar : Prop := ∀ (cv : Key) (b : Array U8 64#usize) (l : List U8) (ctr : U64)
    (len flags : U32), Padded b l → len.val = l.length →
  compress.compress_cv_scalar cv b ctr len flags = ok (compressV cv l ctr flags)

/-- The compression over registers of four words, one for each row of the state. -/
def CompressRows : Prop := ∀ (cv : Key) (cv0 cv1 iv0 : Array U32 4#usize) (b : Array U8 64#usize)
    (l : List U8) (ctr : U64) (len flags : U32),
  cv0.val ++ cv1.val = cv.val → iv0.val = [0x6a09e667#u32, 0xbb67ae85#u32, 0x3c6ef372#u32, 0xa54ff53a#u32] →
  Padded b l → len.val = l.length →
  ∃ o0 o1, compress.compress_block_u32x4 SI () cv0 cv1 iv0 b ctr len flags = ok (o0, o1) ∧
    o0.val ++ o1.val = (compressV cv l ctr flags).val

/-- The compression to 64 bytes, which start with the chaining value. -/
def CompressXof : Prop := ∀ (cv : Key) (b : Array U8 64#usize) (l : List U8) (ctr : U64)
    (len flags : U32) (out : Array U8 64#usize), Padded b l → len.val = l.length →
  ∃ out' : Array U8 64#usize,
    compress.compress_xof_u32x4 SI () cv b ctr len flags out = ok out' ∧
    out'.val.take 32 = (bytesV (compressV cv l ctr flags)).val

/-! ## Kernel4.lean -/

/-- The kernel that hashes four chunks at once, one word of each in a register. -/
def Kernel4 : Prop := ∀ (key : Key) (chunks : Array (Array U8 1024#usize) 4#usize) (ctr : U64)
    (flags : U32) (out : Slice Cv), out.val.length = 4 → ctr.val + 3 ≤ U64.max →
  ∃ out' : Slice Cv, simd.hash_4_chunks_u32x4 SI () key chunks ctr flags out = ok out' ∧
    out'.val.length = 4 ∧
    ∀ i (hi : i < 4) (c : U64), c.val = ctr.val + i →
      out'.val[i]! = chunkV key (chunks.val[i]!).val c flags 0#u32

/-! ## Chunk.lean -/

/-- The leaves of the model, and the functions of production that hash one chunk. -/
structure ChunkSpec : Prop where
  total : ∀ (key : Key) (s : Slice U8) (ctr : U64) (flags root : U32), s.val.length ≤ 1024 →
    formal.environment.model.chunk key s ctr flags root = ok (chunkV key s.val ctr flags root)
  single : ∀ (key : Key) (s : Slice U8) (ctr : U64) (flags : U32) (b : Bool),
    s.val.length ≤ 1024 →
    compress.hash_single_chunk_u32x4 SI () key s ctr flags b =
      ok (chunkV key s.val ctr flags (rootFlag b))
  short : ∀ s : Slice U8, s.val.length ≤ 1024 →
    hash s = ok (chunkV formal.environment.model.IV s.val 0#u64 0#u32 8#u32)
  dispatch : ∀ (key : Key) (s : Slice U8) (ctr : U64) (flags : U32) (b : Bool),
    s.val.length ≤ 1024 →
    simd.hash_slice_single_dispatch key s ctr flags b =
      ok (chunkV key s.val ctr flags (rootFlag b))

/-- What a last compression `o` returns: `f` of no root flag as a chaining value and, when its
counter is zero, `f` of the root flag as a digest. -/
structure OutputIs (o : tree.Output) (ctr : U64) (f : U32 → Cv) : Prop where
  counter : o.counter = ctr
  cv : tree.Output.chaining_value o = ok (f 0#u32)
  root : ctr = 0#u64 → tree.Output.root_hash_bytes o = ok (f 8#u32)

/-- The inner nodes of the model, and the functions of production that merge two subtrees. -/
structure ParentSpec : Prop where
  total : ∀ (key : Key) (l r : Cv) (flags root : U32),
    formal.environment.model.parent key l r flags root = ok (parentV key l r flags root)
  cv : ∀ (key : Key) (l r : Cv) (flags : U32),
    tree.parent_cv l r key flags = ok (parentV key l r flags 0#u32)
  output : ∀ (key : Key) (l r : Cv) (flags : U32),
    ∃ o, tree.parent_output l r key flags = ok o ∧ OutputIs o 0#u64 (parentV key l r flags)
  /-- One parent of a kernel, which has put its flags together. -/
  one : ∀ (key : Key) (key0 key1 iv0 : Array U32 4#usize) (b : Array U8 64#usize) (l r : Cv)
      (flags root fl : U32),
    key0.val ++ key1.val = key.val →
    iv0.val = [0x6a09e667#u32, 0xbb67ae85#u32, 0x3c6ef372#u32, 0xa54ff53a#u32] →
    b.val = l.val ++ r.val → fl = flags ||| 4#u32 ||| root →
    simd.compress_parent_one_u32x4 SI () key0 key1 iv0 b fl = ok (parentV key l r flags root)

/-- `CS st key ctr flags l`: the state `st` has absorbed the bytes `l` of chunk number `ctr`. -/
structure ChunkStateSpec (CS : tree.ChunkState → Key → U64 → U32 → List U8 → Prop) : Prop where
  new : ∀ key ctr flags, ∃ st, tree.ChunkState.new key ctr flags = ok st ∧ CS st key ctr flags []
  bound : ∀ {st key ctr flags l}, CS st key ctr flags l →
    l.length ≤ 1024 ∧ st.chunk_counter = ctr ∧ st.flags = flags
  /-- An empty state differs from a new one in its counter only. -/
  move : ∀ {st key ctr flags} (ctr' : U64), CS st key ctr flags [] →
    CS { st with chunk_counter := ctr' } key ctr' flags []
  len : ∀ {st key ctr flags l}, CS st key ctr flags l →
    ∃ n : Usize, tree.ChunkState.len st = ok n ∧ n.val = l.length
  update : ∀ {st key ctr flags l} (s : Slice U8), CS st key ctr flags l →
    l.length + s.val.length ≤ 1024 →
    ∃ st', tree.ChunkState.update st s = ok st' ∧ CS st' key ctr flags (l ++ s.val)
  output : ∀ {st key ctr flags l}, CS st key ctr flags l →
    ∃ o, tree.ChunkState.output st = ok o ∧ OutputIs o ctr (chunkV key l ctr flags)

/-! ## Tree.lean -/

/-- The tree of the model: it returns, and what its cases are. The first chunk of the right
subtree is chunk number `ctr + left / 1024`. -/
structure TreeSpec : Prop where
  total : ∀ (key : Key) (s : Slice U8) (ctr : U64) (flags root : U32),
    ctr.val + s.val.length / 1024 + 1 ≤ U64.max →
    formal.environment.model.tree key s ctr flags root = ok (treeV key s.val ctr flags root)
  leaf : ∀ (key : Key) (l : List U8) (ctr : U64) (flags root : U32), l.length ≤ 1024 →
    treeV key l ctr flags root = chunkV key l ctr flags root
  /-- `k` chunks on the left, a power of two, and at least one byte and at most `k` chunks on the
  right. -/
  node : ∀ (key : Key) (l r : List U8) (ctr ctr' : U64) (flags root : U32) (k : Nat),
    l.length = 2 ^ k * 1024 → 0 < r.length → r.length ≤ 2 ^ k * 1024 →
    (l ++ r).length ≤ Usize.max → ctr'.val = ctr.val + 2 ^ k →
    ctr.val + (l ++ r).length / 1024 + 1 ≤ U64.max →
    treeV key (l ++ r) ctr flags root =
      parentV key (treeV key l ctr flags 0#u32) (treeV key r ctr' flags 0#u32) flags root

/-! ## OneShot.lean -/

/-- Production's one-shot hashing of a contiguous message or subtree. The length leaves room for one
more chunk in `usize`: every Rust slice has at most `isize::MAX` bytes. -/
def OneShot : Prop := ∀ (key : Key) (s : Slice U8) (ctr : U64) (flags : U32) (b : Bool),
  s.val.length + 1024 ≤ Usize.max →
  ctr.val + s.val.length / 1024 + 1 ≤ U64.max →
  simd.hash_slice_single_dispatch key s ctr flags b =
    ok (treeV key s.val ctr flags (rootFlag b))

/-! ## Stream.lean -/

/-- `HS h key flags l`: the hasher `h`, whose input starts at offset zero, has absorbed `l`. -/
structure StreamSpec (HS : Hasher → Key → U32 → List U8 → Prop) : Prop where
  new : ∃ h, Hasher.new = ok h ∧ HS h formal.environment.model.IV 0#u32 []
  update : ∀ {h key flags l} (s : Slice U8), HS h key flags l →
    l.length + s.val.length ≤ Usize.max →
    ∃ h' back, Hasher.update h s = ok (h', back) ∧ HS (back h') key flags (l ++ s.val)
  finalize : ∀ {h key flags l}, HS h key flags l →
    Hasher.finalize h = ok (treeV key l 0#u64 flags 8#u32)

end Blake3
