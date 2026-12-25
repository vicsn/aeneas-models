import CommonwareCryptographyTree.Gen.Funs

/-! # What the proofs about splitting BLAKE3 trees share

The values of the model of BLAKE3 as total functions of lists, the lists of nodes that tile a range
of chunks, and the statements that `Nodes.lean` proves about `hash_range` and `reduce`.
Checked; nothing here is trusted. -/

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

abbrev Key := Array U32 8#usize
abbrev Cv := Array U8 32#usize
abbrev Node := Usize × Cv

/-- The backend of the claims. -/
noncomputable abbrev Ref :=
  blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend

/-- The length of a chunk in the crate `blake3`. -/
theorem chunk_len : blake3.CHUNK_LEN = 1024#usize := by simp only [global_simps]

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

theorem of_spec {α : Type _} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ v, x = ok v ∧ p v := by
  cases x <;> simp_all

theorem ok_of_spec {α : Type _} {x : Result α} {v : α} (h : x ⦃ r => r = v ⦄) : x = ok v := by
  cases x <;> simp_all

/-- The slice of the elements of a list whose length fits in `usize`. -/
def sl {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)

@[simp] theorem sl_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) : (sl l).val = l := by
  simp [sl, h]

@[simp] theorem sl_of_slice {α : Type} (s : Slice α) : sl s.val = s := by
  simp [sl]

/-- The tree of the model over the bytes `l`, whose first chunk is number `a`, with the given root
flag. -/
noncomputable def treeV (l : List U8) (a : Nat) (root : U32) : Cv :=
  valOf (blake3.tree.formal.environment.model.tree blake3.tree.formal.environment.model.IV (sl l)
    ⟨BitVec.ofNat _ a⟩ 0#u32 root)

/-- An inner node of the model. -/
noncomputable def parentV (l r : Cv) (root : U32) : Cv :=
  valOf (blake3.tree.formal.environment.model.parent blake3.tree.formal.environment.model.IV l r
    0#u32 root)

/-- The digest of the message `m`, which `model.hash` returns (`HashTotal`). -/
noncomputable def hashV (m : List U8) : Cv := treeV m 0 8#u32

/-- The chunks of a message, of which the last can be partial. -/
def chunks (m : List U8) : Nat := (m.length + 1023) / 1024

/-- The end of a range of complete chunks: the last one takes the partial chunk. -/
def tileEnd (m : List U8) (b : Nat) : Nat := if b = m.length / 1024 then chunks m else b

/-- The chaining value of the `n` chunks of `m` that start at chunk `a`. -/
noncomputable def subtreeV (m : List U8) (a n : Nat) : Cv :=
  treeV ((m.drop (a * 1024)).take (n * 1024)) a 0#u32

/-- `Tiles m a b l`: the nodes `l` are, in order, aligned subtrees of `m` that cover the chunks
from `a` to `b`. -/
inductive Tiles (m : List U8) : Nat → Nat → List Node → Prop where
  | nil (a : Nat) : Tiles m a a []
  | cons (a b k : Nat) (c : Usize) (l : List Node) : c.val = 2 ^ k → 2 ^ k ∣ a → a + 2 ^ k ≤ b →
    Tiles m (a + 2 ^ k) b l → Tiles m a b ((c, subtreeV m a (2 ^ k)) :: l)

theorem Tiles.append {m : List U8} {a b c : Nat} {l l' : List Node} (h : Tiles m a b l)
    (h' : Tiles m b c l') : Tiles m a c (l ++ l') := by
  have hle : ∀ {x y : Nat} {l : List Node}, Tiles m x y l → x ≤ y := by
    intro x y l h
    induction h with
    | nil => omega
    | cons _ _ _ _ _ _ _ h _ _ => omega
  induction h with
  | nil => simpa using h'
  | cons a b k n l h1 h2 h3 _ ih =>
    exact .cons a c k n _ h1 h2 (by have := hle h'; omega) (ih h')

theorem Tiles.ne_nil {m : List U8} {a b : Nat} {l : List Node} (h : Tiles m a b l) (hab : a < b) :
    l ≠ [] := by
  cases h with
  | nil => omega
  | cons => simp

theorem Tiles.length_le {m : List U8} {a b : Nat} {l : List Node} (h : Tiles m a b l) :
    a + l.length ≤ b := by
  induction h with
  | nil => simp
  | cons _ _ k _ _ _ _ _ _ ih =>
    have : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [List.length_cons]
    omega

/-- The items that a `Peekable` has left. -/
inductive PeekYields {I T : Type} (inst : Iterator I T) :
    core.iter.adapters.peekable.Peekable I T → List T → Prop where
  | none (it : I) (l : List T) : Iterator.Yields inst it l → PeekYields inst ⟨it, .none⟩ l
  | some (it : I) (x : T) (l : List T) : Iterator.Yields inst it l →
    PeekYields inst ⟨it, .some (.some x)⟩ (x :: l)
  | done (it : I) : PeekYields inst ⟨it, .some .none⟩ []

/-! ## Statements proved in Nodes.lean -/

/-- The model hashes every message. -/
def HashTotal : Prop := ∀ s : Slice U8,
  blake3.tree.formal.environment.model.hash s = ok (hashV s.val)

/-- `hash_range` on a range of complete chunks that is neither empty nor the whole message: it
returns nodes that tile the range, and the partial chunk after it if the range is the last. (On the
whole of a message of more than `usize::MAX - 1023` bytes the length of the first node overflows.) -/
def HashRange : Prop := ∀ (s : Slice U8) (r : core.ops.range.Range Usize),
  r.start.val < r.end.val → r.end.val ≤ s.val.length / 1024 →
  (r.start.val ≠ 0 ∨ r.end.val ≠ s.val.length / 1024) →
  ∃ v : alloc.vec.Vec Node,
    blake3.tree.formal.environment.harness.hash_range Ref s r = ok v ∧
    Tiles s.val r.start.val (tileEnd s.val r.end.val) v.val

/-- `reduce` on at least two nodes that tile a message: it returns the digest and consumes all of
them. -/
def Reduce : Prop := ∀ {I : Type} (inst : Iterator I Node)
  (p : core.iter.adapters.peekable.Peekable I Node) (l : List Node) (m : List U8) (n : Usize),
  PeekYields inst p l → Tiles m 0 (chunks m) l → 2 ≤ l.length → m.length ≤ Usize.max →
  n.val = chunks m →
  ∃ p', blake3.tree.reduce Ref inst p n true = ok (hashV m, p') ∧ PeekYields inst p' []

end Blake3Tree
