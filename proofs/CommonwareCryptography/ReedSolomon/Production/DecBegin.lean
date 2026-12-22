module
public import CommonwareCryptography.ReedSolomon.Production.DecWork

/-! # `DecoderWork::decode_begin`

Its three outcomes, for the numbers of received shards. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-- `bind_eq` for a program whose second result does not matter. -/
theorem bind_fst {α β γ : Type _} {m : RustM α} {f : α → RustM (β × γ)} {x : α} {r : β}
    (h : m = .ok x) (h' : ∃ b, f x = .ok (r, b)) : ∃ b, Std.bind m f = .ok (r, b) := by
  rw [h, Std.bind_ok]
  exact h'

/-- What `decode_begin` lends. -/
abbrev Lent := core.result.Result (Option (View × Std.Usize × Std.Usize × Bits)) Error

theorem begin_few (d : DWork) (hs : d.original_received_count.val + d.recovery_received_count.val <
    d.original_count.val) :
    ∃ e bk, rate.decoder_work.DecoderWork.decode_begin d = .ok (core.result.Result.Err e, bk) := by
  obtain ⟨i, e1, h1⟩ := add_ok d.original_received_count d.recovery_received_count
    (by have := d.original_count.hBounds; scalar_tac)
  unfold rate.decoder_work.DecoderWork.decode_begin
  simp only [e1, Std.bind_ok]
  rw [ite_eq_left (by scalar_tac)]
  exact ⟨_, _, rfl⟩

theorem begin_all (d : DWork) (h65 : d.recovery_received_count.val ≤ 65536)
    (hO : d.original_count.val ≤ 65536)
    (h : d.original_received_count.val = d.original_count.val) :
    ∃ bk, rate.decoder_work.DecoderWork.decode_begin d = .ok (core.result.Result.Ok none, bk) := by
  obtain ⟨i, e1, h1⟩ := add_ok d.original_received_count d.recovery_received_count
    (by scalar_tac)
  unfold rate.decoder_work.DecoderWork.decode_begin
  simp only [e1, Std.bind_ok]
  rw [ite_eq_right (by scalar_tac), ite_eq_left (UScalar.eq_of_val_eq h)]
  exact ⟨_, rfl⟩

theorem begin_some (d : DWork) (h65 : d.recovery_received_count.val ≤ 65536)
    (hO : d.original_count.val ≤ 65536) (hwf : WF (sview d.shards))
    (hs : d.original_count.val ≤ d.original_received_count.val + d.recovery_received_count.val)
    (h : d.original_received_count.val < d.original_count.val) :
    ∃ bk : Lent → DWork, rate.decoder_work.DecoderWork.decode_begin d = .ok (core.result.Result.Ok
        (some (sview d.shards, d.original_count, d.recovery_count, d.received)), bk) ∧
      ∀ v : View, Upd (sview d.shards) v → bk (core.result.Result.Ok
        (some ({ sview d.shards with data := v.data }, d.original_count, d.recovery_count,
          d.received))) = withView d v := by
  obtain ⟨i, e1, h1⟩ := add_ok d.original_received_count d.recovery_received_count
    (by scalar_tac)
  obtain ⟨b, e2, hb⟩ := as_ref_mut_ok d.shards hwf
  unfold rate.decoder_work.DecoderWork.decode_begin
  simp only [e1, Std.bind_ok]
  rw [ite_eq_right (by scalar_tac), ite_eq_right (fun h' => by rw [h'] at h; omega), e2]
  simp only [Std.bind_ok, uncurry_apply_pair]
  refine ⟨_, rfl, fun v hu => ?_⟩
  have := hb { sview d.shards with data := v.data } hu.2.2
  simp only [this]

/-! ## The received positions -/

open Finset in
/-- The set of received positions has as many members as there are marks. -/
theorem card_marks (K : Finset Nat) (gO gR : Nat → Bool) (ob rb O R : Nat)
    (hd : ob + O ≤ rb ∨ rb + R ≤ ob)
    (hK : ∀ p, p ∈ K ↔ ((ob ≤ p ∧ p < ob + O ∧ gO (p - ob) = true) ∨
      (rb ≤ p ∧ p < rb + R ∧ gR (p - rb) = true))) : K.card = marks gO O + marks gR R := by
  have e : K = ((range O).filter (fun x => gO x = true)).image (fun x => ob + x) ∪
      ((range R).filter (fun x => gR x = true)).image (fun x => rb + x) := by
    ext p
    rw [hK, mem_union, mem_image, mem_image]
    simp only [mem_filter, mem_range]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨p - ob, ⟨by omega, h3⟩, by omega⟩
      · exact Or.inr ⟨p - rb, ⟨by omega, h3⟩, by omega⟩
    · rintro (⟨x, ⟨h1, h2⟩, h3⟩ | ⟨x, ⟨h1, h2⟩, h3⟩)
      · refine Or.inl ⟨by omega, by omega, ?_⟩
        rw [← h3, Nat.add_sub_cancel_left]
        exact h2
      · refine Or.inr ⟨by omega, by omega, ?_⟩
        rw [← h3, Nat.add_sub_cancel_left]
        exact h2
  have hdis : Disjoint (((range O).filter (fun x => gO x = true)).image (fun x => ob + x))
      (((range R).filter (fun x => gR x = true)).image (fun x => rb + x)) := by
    rw [disjoint_left]
    intro p h1 h2
    simp only [mem_image, mem_filter, mem_range] at h1 h2
    obtain ⟨x, ⟨hx, -⟩, rfl⟩ := h1
    obtain ⟨y, ⟨hy, -⟩, h⟩ := h2
    omega
  rw [e, card_union_of_disjoint hdis,
    card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),
    card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)]
  rfl

/-- The elements `k` of the shards, then zeros. -/
theorem elements_exist (f : Nat → Std.U16) (n : Std.Usize) (m : Nat) :
    ∃ el : alloc.vec.Vec Std.U16, el.val.length = n.val ∧
      ∀ j < n.val, el.val[j]! = if j < m then f j else 0#u16 := by
  have hl : ((List.range n.val).map (fun j => if j < m then f j else 0#u16)).length = n.val := by
    simp
  refine ⟨alloc.vec.Vec.from ((List.range n.val).map (fun j => if j < m then f j else 0#u16))
    (by rw [hl]; scalar_tac), ?_, fun j hj => ?_⟩
  · rw [alloc.vec.Vec.from_val]
    exact hl
  · rw [alloc.vec.Vec.from_val, getElem!_pos _ j (by rw [hl]; exact hj)]
    simp

end
end
end commonware_cryptography.reed_solomon.production
