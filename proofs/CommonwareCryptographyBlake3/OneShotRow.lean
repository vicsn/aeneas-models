import CommonwareCryptographyBlake3.OneShotOps

/-! # Rows of chunks and parents

The portable kernels hash a row of chunks, or of parents, one at a time. A row that holds the values
of adjacent subtrees of one size becomes, by one row of parents, a row of half as many subtrees of
twice the size. Checked; nothing here is trusted. -/

namespace Blake3.OneShotRow
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps

theorem as_chunks {α : Type} [Inhabited α] (N : Usize) (hN : 0 < N.val) (s : Slice α) :
    ∃ c t, core.slice.Slice.as_chunks N s = ok (c, t) ∧ c.val.length = s.val.length / N.val ∧
      t.val = s.val.drop (s.val.length / N.val * N.val) ∧
      ∀ i, i < s.val.length / N.val →
        (c.val[i]!).val = (s.val.drop (i * N.val)).take N.val := by
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right (by omega)]
  have hv : (⟨ (s.length / N.val) * N.val ⟩ : Usize).val = s.val.length / N.val * N.val := by
    have h1 := s.property
    have h2 := Nat.div_mul_le_self s.val.length N.val
    have h3 : s.val.length < 2 ^ System.Platform.numBits := by scalar_tac
    have h4 : N.val < 2 ^ System.Platform.numBits := by scalar_tac
    show (BitVec.ofNat System.Platform.numBits s.val.length /
      BitVec.ofNat System.Platform.numBits N.val * BitVec.ofNat System.Platform.numBits N.val).toNat = _
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, rfl, by simp, by rw [Slice.getElem!_val_drop, hv], ?_⟩
  intro i hi
  rw [Slice.from_val, getElem!_pos _ i (by simpa using hi)]
  simp [List.arrayChunks, List.arrayChunk]

theorem flat_length (l : List Cv) : (l.flatMap (·.val)).length = l.length * 32 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, cv_len, List.length_cons]; omega

theorem flat_drop (l : List Cv) (i : Nat) :
    (l.flatMap (·.val)).drop (i * 32) = (l.drop i).flatMap (·.val) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x l =>
      have h := cv_len x
      rw [List.flatMap_cons, List.drop_succ_cons, ← ih l, List.drop_append,
        List.drop_of_length_le (by omega), h]
      simp only [List.nil_append]
      congr 1; omega

/-- The blocks of a row of chaining values. -/
theorem pairs (src : Slice Cv) (m : Nat) (h : src.val.length = 2 * m) (hm : m ≤ 8) :
    ∃ (s : Slice U8) (c : Slice (Array U8 64#usize)) (t : Slice U8),
      core.slice.SliceArray.as_flattened src = ok s ∧
      core.slice.Slice.as_chunks 64#usize s = ok (c, t) ∧ c.val.length = m ∧
      ∀ i, i < m → (c.val[i]!).val = (src.val[2 * i]!).val ++ (src.val[2 * i + 1]!).val := by
  have hf := flat_length src.val
  have hu : (src.val.flatMap (·.val)).length ≤ Usize.max := by scalar_tac
  obtain ⟨c, t, h1, h2, -, h3⟩ := as_chunks 64#usize (by simp) (Slice.from _ hu)
  rw [Slice.from_val] at h2 h3
  simp only [hf, h] at h2 h3
  refine ⟨_, c, t, ?_, h1, by rw [h2]; simp; omega, ?_⟩
  · unfold core.slice.SliceArray.as_flattened
    exact dite_eq_left (show (core.slice.SliceArray.flatten src).length ≤ Usize.max from hu)
  · intro i hi
    rw [h3 i (by simp; omega)]
    have e : i * (64#usize).val = (2 * i) * 32 := by simp; omega
    rw [e, flat_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.flatMap_cons, List.flatMap_cons, getElem!_pos src.val (2 * i) (by omega),
      getElem!_pos src.val (2 * i + 1) (by omega), ← List.append_assoc]
    exact List.take_left' (by simp)

theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases e : j = i
  · subst e; simp [List.getElem!_eq_getElem?_getD, h]
  · simp [List.getElem!_eq_getElem?_getD, e, List.getElem?_set_ne (Ne.symm e)]

theorem parents_loop (hp : ParentSpec) (key : Key) (flags fl : U32) (hfl : fl = flags ||| 4#u32)
    (key0 key1 iv0 : Array U32 4#usize) (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0)
    (ps : Slice (Array U8 64#usize)) (count : Usize) (L R : Nat → Cv)
    (hc : ps.val.length = count.val)
    (hps : ∀ i, i < count.val → (ps.val[i]!).val = (L i).val ++ (R i).val) :
    ∀ (d : Nat) (idx : Usize) (out : Slice Cv), idx.val + d = count.val →
    out.val.length = count.val →
    (∀ i, i < idx.val → out.val[i]! = parentV key (L i) (R i) flags 0#u32) →
    ∃ out' : Slice Cv, simd.compress_parents_in_portable_loop SI () ps fl out count idx iv0 key0 key1 =
      ok out' ∧ out'.val.length = count.val ∧
      ∀ i, i < count.val → out'.val[i]! = parentV key (L i) (R i) flags 0#u32 := by
  intro d
  induction d with
  | zero =>
    intro idx out hd ho hi
    rw [simd.compress_parents_in_portable_loop.eq_1, ite_eq_right (by scalar_tac)]
    exact ⟨out, rfl, ho, fun i h => hi i (by omega)⟩
  | succ d ih =>
    intro idx out hd ho hi
    have hlt : idx.val < count.val := by omega
    have hcb := count.hBounds
    rw [simd.compress_parents_in_portable_loop.eq_1, ite_eq_left (by scalar_tac)]
    obtain ⟨i1, h1, h1v⟩ := eq_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have hone := hp.one key key0 key1 iv0 (ps.val[idx.val]!) (L idx.val) (R idx.val) flags 0#u32 fl
      hk hiv (hps _ hlt) (by rw [hfl, or_zero])
    simp only [slice_index ps idx (by omega), bind_tc_ok, bind_ok, hone,
      slice_update out idx _ (by omega : idx.val < out.val.length), h1]
    apply ih i1 _ (by rw [h1v]; simp; omega) (by simpa using ho)
    intro i hlt'
    rw [Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    split
    · subst_vars; rfl
    · exact hi i (by simp at h1v; omega)

theorem lanes : SI.U32_LANES = ok 2#usize := by
  show ok _ = ok _
  simp [global_simps]

/-- One row of parents. -/
theorem parents (hp : ParentSpec) (key : Key) (flags fl : U32) (hfl : fl = flags ||| 4#u32)
    (ps : Slice (Array U8 64#usize)) (out : Slice Cv) (m : Nat) (L R : Nat → Cv)
    (hc : ps.val.length = m) (ho : out.val.length = m)
    (hps : ∀ i, i < m → (ps.val[i]!).val = (L i).val ++ (R i).val) :
    ∃ out' : Slice Cv, simd.compress_parents_in_portable SI () key ps fl out = ok out' ∧
      out'.val.length = m ∧ ∀ i, i < m → out'.val[i]! = parentV key (L i) (R i) flags 0#u32 := by
  unfold simd.compress_parents_in_portable
  have hl : (Slice.len ps).val = m := by simp [hc]
  obtain ⟨s, s0, s1, iv0, key0, key1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := loads key
  simp only [lanes, bind_tc_ok, bind_ok]
  by_cases hm : 0 < m
  · rw [ite_eq_left (by scalar_tac)]
    simp only [h1, h2, h3, h4, h5, h6, bind_tc_ok, bind_ok]
    rw [← hl]
    exact parents_loop hp key flags fl hfl key0 key1 iv0 h8 h7 ps (Slice.len ps) L R (by omega)
      (by simpa [hl] using hps) m 0#usize out (by simp [hc]) (by omega) (by simp)
  · rw [ite_eq_right (by scalar_tac)]
    exact ⟨out, rfl, ho, fun i h => by omega⟩

theorem V_chunk (ht : TreeSpec) (key : Key) (flags : U32) (c : Nat) (ctr : U64) (l : List U8)
    (root : U32) (hc : ctr.val = c) (hl : l.length ≤ 1024) :
    chunkV key l ctr flags root = V key flags c l root := by
  rw [V, ht.leaf _ _ _ _ _ hl, eq_u64 hc]

theorem counter (base : U64) (i : Usize) (h : base.val + i.val ≤ U64.max) :
    ∃ x : U64, base + UScalar.cast .U64 i = ok x ∧ x.val = base.val + i.val := by
  have e : (UScalar.cast .U64 i).val = i.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  obtain ⟨x, hx, hv⟩ := eq_of_spec (U64.add_spec (x := base) (y := UScalar.cast .U64 i) (by rw [e]; exact h))
  exact ⟨x, hx, by rw [hv, e]⟩

theorem chunks_loop (hch : ChunkSpec) (ht : TreeSpec) (key : Key) (flags : U32) (base : U64)
    (cs : Slice (Array U8 1024#usize)) (n : Usize) (hc : cs.val.length = n.val)
    (hb : base.val + n.val ≤ U64.max) :
    ∀ (d : Nat) (idx : Usize) (out : Slice Cv), idx.val + d = n.val →
    out.val.length = n.val →
    (∀ i, i < idx.val → out.val[i]! = V key flags (base.val + i) (cs.val[i]!).val 0#u32) →
    ∃ out' : Slice Cv, simd.hash_chunks_in_portable_loop SI () key cs base flags out n idx = ok out' ∧
      out'.val.length = n.val ∧
      ∀ i, i < n.val → out'.val[i]! = V key flags (base.val + i) (cs.val[i]!).val 0#u32 := by
  intro d
  induction d with
  | zero =>
    intro idx out hd ho hi
    rw [simd.hash_chunks_in_portable_loop.eq_1, ite_eq_right (by scalar_tac)]
    exact ⟨out, rfl, ho, fun i h => hi i (by omega)⟩
  | succ d ih =>
    intro idx out hd ho hi
    have hcb := n.hBounds
    rw [simd.hash_chunks_in_portable_loop.eq_1, ite_eq_left (by scalar_tac)]
    obtain ⟨i1, h1, h1v⟩ := eq_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    obtain ⟨x, hx, hxv⟩ := counter base idx (by omega)
    have hl : (Array.to_slice (cs.val[idx.val]!)).val = (cs.val[idx.val]!).val := by simp
    have hl' : (cs.val[idx.val]!).val.length = 1024 := (cs.val[idx.val]!).property
    have hone := hch.single key (Array.to_slice (cs.val[idx.val]!)) x flags false (by rw [hl]; omega)
    simp only [lift, slice_index cs idx (by omega), bind_tc_ok, bind_ok, hx, hone,
      slice_update out idx _ (by omega : idx.val < out.val.length), h1]
    apply ih i1 _ (by rw [h1v]; simp; omega) (by simpa using ho)
    intro i hlt'
    rw [Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    split
    · subst_vars
      rw [hl]
      exact V_chunk ht key flags _ _ _ _ hxv (by omega)
    · exact hi i (by simp at h1v; omega)

/-- One row of chunks. -/
theorem chunks (hch : ChunkSpec) (ht : TreeSpec) (key : Key) (flags : U32) (base : U64)
    (cs : Slice (Array U8 1024#usize)) (out : Slice Cv) (n : Nat) (hc : cs.val.length = n)
    (ho : out.val.length = n) (hb : base.val + n ≤ U64.max) :
    ∃ out' : Slice Cv, simd.hash_chunks_in_portable SI () key cs base flags out = ok out' ∧
      out'.val.length = n ∧
      ∀ i, i < n → out'.val[i]! = V key flags (base.val + i) (cs.val[i]!).val 0#u32 := by
  unfold simd.hash_chunks_in_portable
  have hl : (Slice.len cs).val = n := by simp [hc]
  simp only [lanes, bind_tc_ok, bind_ok]
  rw [← hl]
  exact chunks_loop hch ht key flags base cs (Slice.len cs) (by omega) (by omega) n 0#usize out
    (by simp [hc]) (by omega) (by simp)

/-- The first `m` values of `w` are those of the subtrees of `2 ^ h` chunks of `l`. -/
def Row (key : Key) (flags : U32) (c h m : Nat) (w : List Cv) (l : List U8) : Prop :=
  ∀ i, i < m → w[i]! =
    V key flags (c + i * 2 ^ h) ((l.drop (i * (2 ^ h * 1024))).take (2 ^ h * 1024)) 0#u32

variable {key : Key} {flags : U32} {c h m : Nat} {w : List Cv} {l : List U8}

theorem Row.node (ht : TreeSpec) (hr : Row key flags c h (2 * m) w l)
    (hl : l.length = 2 * m * (2 ^ h * 1024)) (hu : l.length ≤ Usize.max)
    (hc : c + l.length / 1024 + 1 ≤ U64.max) (root : U32) (i : Nat) (hi : i < m) :
    parentV key w[2 * i]! w[2 * i + 1]! flags root =
      V key flags (c + i * 2 ^ (h + 1))
        ((l.drop (i * (2 ^ (h + 1) * 1024))).take (2 ^ (h + 1) * 1024)) root := by
  rw [hr _ (by omega), hr _ (by omega)]
  have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by omega)
  rw [h2]
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ h := ⟨_, rfl⟩
  rw [← hP] at hl hpos ⊢
  have e1 : i * (2 * P * 1024) = 2 * i * (P * 1024) := by ring
  have e2 : (2 * i + 1) * (P * 1024) = 2 * i * (P * 1024) + P * 1024 := by ring
  have e3 : i * (2 * P) = 2 * i * P := by ring
  have e4 : 2 * P * 1024 = P * 1024 + P * 1024 := by ring
  have e5 : (2 * i + 1) * P = 2 * i * P + P := by ring
  have hb : (2 * i + 2) * (P * 1024) ≤ 2 * m * (P * 1024) := Nat.mul_le_mul_right _ (by omega)
  have e6 : (2 * i + 2) * (P * 1024) = 2 * i * (P * 1024) + P * 1024 + P * 1024 := by ring
  have e7 : 2 * i * (P * 1024) = 2 * i * P * 1024 := by ring
  rw [e1, e2, e3, e4, e5, List.take_add, List.drop_drop]
  generalize 2 * m * (P * 1024) = M at *
  generalize (2 * i + 2) * (P * 1024) = N at *
  generalize 2 * i * P = X at *
  generalize 2 * i * (P * 1024) = A at *
  have la : (l.take A).length = A := by rw [List.length_take]; omega
  have ls : ((l.drop A).take (P * 1024)).length = P * 1024 := by
    rw [List.length_take, List.length_drop]; omega
  have lt : ((l.drop (A + P * 1024)).take (P * 1024)).length = P * 1024 := by
    rw [List.length_take, List.length_drop]; omega
  have := V_node (key := key) (flags := flags) (c := c) ht (l.take A) _ _ root h
    (by rw [ls, hP]) (by rw [lt]; omega) (by rw [lt, hP])
    (by rw [List.length_append, ls, lt]; omega) (by rw [la, e7]; exact Dvd.intro_left _ rfl)
    (by rw [List.length_append, List.length_append, la, ls, lt]; omega)
  rw [List.length_append, la, ls] at this
  have q1 : A / 1024 = X := by omega
  have q2 : (A + P * 1024) / 1024 = X + P := by omega
  rw [q1, q2] at this
  exact this.symm

end Blake3.OneShotRow
