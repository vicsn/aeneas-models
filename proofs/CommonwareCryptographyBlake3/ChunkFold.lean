import CommonwareCryptographyBlake3.Spec
import LawfulCheck.Result

/-! # A chunk is a fold of the compression function over its blocks

`foldV` compresses the blocks of a chunk in sequence, all but the last full. The model's `chunk`
returns the bytes of this fold, and its `parent` the bytes of one compression.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkFold

theorem exists_ok {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  obtain ⟨v, hv⟩ := (LawfulCheck.exists_ok_iff_spec m).mpr (WP.spec_mono h fun _ _ => trivial)
  subst hv
  exact ⟨v, rfl, by simpa using h⟩

theorem eq_ok {α : Type} {m : Result α} {v : α} (h : WP.spec m fun r => r = v) : m = ok v := by
  obtain ⟨w, rfl, rfl⟩ := exists_ok h; rfl

/-- The last chaining value of a chunk whose remaining bytes are `l`. -/
noncomputable def foldV (ctr : U64) (flags root : U32) (cv : Key) (start : U32) (l : List U8) : Key :=
  if 64 < l.length then
    foldV ctr flags root (compressV cv (l.take 64) ctr (flags ||| start)) 0#u32 (l.drop 64)
  else compressV cv l ctr (flags ||| start ||| 2#u32 ||| root)
termination_by l.length
decreasing_by simp; omega

theorem foldV_long {ctr flags root cv start l} (h : 64 < l.length) :
    foldV ctr flags root cv start l =
      foldV ctr flags root (compressV cv (l.take 64) ctr (flags ||| start)) 0#u32 (l.drop 64) := by
  rw [foldV, ite_eq_left h]

theorem foldV_short {ctr flags root cv start l} (h : l.length ≤ 64) :
    foldV ctr flags root cv start l = compressV cv l ctr (flags ||| start ||| 2#u32 ||| root) := by
  rw [foldV, ite_eq_right (by omega)]

theorem foldV_block {ctr flags root cv start a t} (ha : a.length = 64) (ht : t ≠ []) :
    foldV ctr flags root cv start (a ++ t) =
      foldV ctr flags root (compressV cv a ctr (flags ||| start)) 0#u32 t := by
  have := List.length_pos_iff.mpr ht
  rw [foldV_long (by simp; omega), List.take_left' ha, List.drop_left' ha]

theorem chunk_loop (hc : CompressTotal) (s : Slice U8) (ctr : U64) (flags : U32) :
    ∀ (n : Nat) (cv : Key) (i : Usize) (start : U32), i.val ≤ s.val.length → s.val.length - i.val ≤ n →
      WP.spec (lawful.environment.model.chunk_loop s ctr flags cv i start) fun (cv', i', start') =>
        i'.val ≤ s.val.length ∧ s.val.length - i'.val ≤ 64 ∧
        ∀ root, foldV ctr flags root cv start (s.val.drop i.val) =
          compressV cv' (s.val.drop i'.val) ctr (flags ||| start' ||| 2#u32 ||| root) := by
  intro n
  induction n with
  | zero =>
    intro cv i start hi hn
    rw [lawful.environment.model.chunk_loop]
    step as ⟨d, hd⟩
    rw [ite_eq_right (by simp only [global_simps]; scalar_tac)]
    simp only [WP.spec_ok]
    exact ⟨hi, by omega, fun root => foldV_short (by simp; omega)⟩
  | succ n ih =>
    intro cv i start hi hn
    rw [lawful.environment.model.chunk_loop]
    step as ⟨d, hd⟩
    split
    · rename_i h
      have h64 : 64 < s.val.length - i.val := by simp only [global_simps] at h; scalar_tac
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = i.val + 64 := by simp only [global_simps] at hi2; scalar_tac
      step as ⟨b, hb⟩
      have hbl : b.val = (s.val.drop i.val).take 64 := by
        simp [hb, List.slice, hi2']
      simp only [lift, Std.bind_ok]
      rw [hc _ _ _ _ (by rw [hbl]; simp)]
      simp only [Std.bind_ok]
      refine WP.spec_mono (ih _ i2 0#u32 (by omega) (by omega)) ?_
      rintro ⟨cv', i', start'⟩ ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun root => ?_⟩
      rw [foldV_long (by simp; omega), ← h3 root, hbl, List.drop_drop, hi2']
    · rename_i h
      simp only [WP.spec_ok]
      have h64 : s.val.length - i.val ≤ 64 := by simp only [global_simps] at h; scalar_tac
      exact ⟨hi, h64, fun root => foldV_short (by simp; omega)⟩

theorem chunk_eq (hc : CompressTotal) (hb : BytesSpec) (key : Key) (s : Slice U8) (ctr : U64)
    (flags root : U32) :
    lawful.environment.model.chunk key s ctr flags root =
      ok (bytesV (foldV ctr flags root key 1#u32 s.val)) := by
  apply eq_ok
  unfold lawful.environment.model.chunk
  apply WP.spec_bind (chunk_loop hc s ctr flags _ key 0#usize _ (by simp) (Nat.le_refl _))
  rintro ⟨cv', i', start'⟩ ⟨h1, h2, h3⟩
  step as ⟨t, ht⟩
  simp only [lift, Std.bind_ok]
  have h := h3 root
  simp only [global_simps] at *
  rw [hc _ _ _ _ (by simp [ht]; omega)]
  simp only [Std.bind_ok, hb.model, WP.spec_ok, ht]
  exact congrArg bytesV (by simpa using h.symm)

theorem chunkV_eq (hc : CompressTotal) (hb : BytesSpec) (key : Key) (l : List U8)
    (hl : l.length ≤ 1024) (ctr : U64) (flags root : U32) :
    chunkV key l ctr flags root = bytesV (foldV ctr flags root key 1#u32 l) := by
  rw [chunkV, chunk_eq hc hb, valOf_ok, sl_val]
  scalar_tac

theorem parent_loop (l r : Cv) : ∀ (n : Nat) (b : Array U8 64#usize) (i : Usize), 32 - i.val = n → i.val ≤ 32 →
    b.val.take i.val = l.val.take i.val → (b.val.drop 32).take i.val = r.val.take i.val →
    WP.spec (lawful.environment.model.parent_loop l r b i) fun b' => b'.val = l.val ++ r.val := by
  intro n
  induction n with
  | zero =>
    intro b i hn hi h1 h2
    rw [lawful.environment.model.parent_loop, ite_eq_right (by scalar_tac)]
    have h32 : i.val = 32 := by omega
    have hl := l.property; have hr := r.property; have hb := b.property
    rw [h32, List.take_of_length_le (l := l.val) (by simp)] at h1
    rw [h32, List.take_of_length_le (l := r.val) (by simp), List.take_of_length_le (by simp)] at h2
    simp only [WP.spec_ok]
    rw [← h1, ← h2, List.take_append_drop]
  | succ n ih =>
    intro b i hn hi h1 h2
    have hl : l.val.length = 32 := by simp
    have hr : r.val.length = 32 := by simp
    have hb : b.val.length = 64 := by simp
    rw [lawful.environment.model.parent_loop, ite_eq_left (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨b1, hb1⟩
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    step as ⟨b2, hb2⟩
    step as ⟨k, hk⟩
    have hj' : j.val = 32 + i.val := by scalar_tac
    have hk' : k.val = i.val + 1 := by scalar_tac
    apply ih _ _ (by omega) (by omega)
    · apply List.ext_getElem?
      intro m
      have := congrArg (·[m]?) h1
      simp only [List.getElem?_take, hb2, hb1, Array.set_val_eq, List.getElem?_set, hj', hk'] at *
      grind
    · apply List.ext_getElem?
      intro m
      have := congrArg (·[m]?) h2
      simp only [List.getElem?_take, List.getElem?_drop, hb2, hb1, Array.set_val_eq, List.getElem?_set, hj', hk'] at *
      grind

theorem parent_eq (hc : CompressTotal) (hb : BytesSpec) (key : Key) (l r : Cv) (flags root : U32) :
    lawful.environment.model.parent key l r flags root =
      ok (bytesV (compressV key (l.val ++ r.val) 0#u64 (flags ||| 4#u32 ||| root))) := by
  apply eq_ok
  unfold lawful.environment.model.parent
  apply WP.spec_bind (parent_loop l r 32 _ 0#usize (by simp) (by simp) (by simp) (by simp))
  intro b hbl
  simp only [lift, Std.bind_ok]
  have : b.to_slice.val = l.val ++ r.val := by simp [hbl]
  simp only [global_simps] at *
  rw [hc _ _ _ _ (by simp [this])]
  simp only [Std.bind_ok, hb.model, WP.spec_ok, this]

theorem parentV_eq (hc : CompressTotal) (hb : BytesSpec) (key : Key) (l r : Cv) (flags root : U32) :
    parentV key l r flags root =
      bytesV (compressV key (l.val ++ r.val) 0#u64 (flags ||| 4#u32 ||| root)) := by
  rw [parentV, parent_eq hc hb, valOf_ok]

end ChunkFold
end Blake3
