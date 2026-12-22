module
public import CommonwareCryptography.ReedSolomon.Production.Layout
public import CommonwareCryptography.ReedSolomon.Production.EngineNew
public import CommonwareCryptography.ReedSolomon.LowBase

/-! # The received positions of the decoders

`DecoderWork` marks the received positions in a `FixedBitSet`, extracted from the model crate as a
vector of booleans. The model's schedules read the same vector as `Flags`. Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.low (np2 flag le_np2 np2_pos np2_eq)
@[expose] public section
noncomputable section

/-- The first step of a program returns `x`. -/
theorem bind_eq {α β : Type _} {m : RustM α} {f : α → RustM β} {x : α} {r : RustM β}
    (h : m = .ok x) (h' : f x = r) : Std.bind m f = r := by
  rw [h, Std.bind_ok]
  exact h'

/-- The set of received positions. -/
abbrev Bits := fixedbitset.FixedBitSet

/-- The received flags of the element model. -/
abbrev MFlags := formal.environment.model.rate.Flags

/-- The bits, as the flags of the model. -/
abbrev flagsOf (b : Bits) : MFlags := { data := b.bits }

/-- Whether bit `p` is set. -/
def bit (b : Bits) (p : Nat) : Bool := flag (flagsOf b) p

abbrev bitIndex := fixedbitset.FixedBitSet.Insts.CoreOpsIndexIndexUsizeBool.index

theorem flag_eq (f : MFlags) (p : Nat) :
    flag f p = (decide (p < f.data.val.length) && f.data.val[p]!) := rfl

theorem bit_eq (b : Bits) (p : Nat) :
    bit b p = (decide (p < b.bits.val.length) && b.bits.val[p]!) := rfl

theorem bit_index_ok (b : Bits) (i : Std.Usize) : bitIndex b i = .ok (bit b i.val) := by
  show fixedbitset.FixedBitSet.Insts.CoreOpsIndexIndexUsizeBool.index b i = _
  apply ok_of_spec
  unfold fixedbitset.FixedBitSet.Insts.CoreOpsIndexIndexUsizeBool.index
    fixedbitset.FixedBitSet.contains
  simp only []
  rw [bit_eq]
  by_cases h : i.val < b.bits.val.length
  · rw [ite_eq_left (show i < b.bits.len by scalar_tac)]
    step as ⟨x, hx⟩
    have : x = b.bits.val[i.val]! := by rw [hx, getElem!_pos b.bits.val i.val h]
    rw [← this]
    cases x <;> simp [h]
  · rw [ite_eq_right (show ¬ i < b.bits.len by scalar_tac)]
    simp [h]

theorem bget_set' (v : alloc.vec.Vec Bool) (i : Std.Usize) (x : Bool) (j : Nat)
    (h : i.val < v.val.length) : (v.set i x).val[j]! = if j = i.val then x else v.val[j]! := by
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj]

theorem bit_set_ok (b : Bits) (i : Std.Usize) (x : Bool) (h : i.val < b.bits.val.length) :
    ∃ b', fixedbitset.FixedBitSet.set b i x = .ok b' ∧
      b'.bits.val.length = b.bits.val.length ∧
      ∀ p, bit b' p = if p = i.val then x else bit b p := by
  apply exists_of_spec
  unfold fixedbitset.FixedBitSet.set
  simp only []
  rw [massert_ok _ (show i < b.bits.len by scalar_tac)]
  simp only [Std.bind_ok]
  step as ⟨y, back, hy, hb⟩
  subst hb
  refine ⟨by simp, fun p => ?_⟩
  rw [bit_eq, bit_eq]
  dsimp only
  rw [bget_set' _ _ _ _ h]
  by_cases hp : p = i.val
  · subst hp; simp [h]
  · simp [hp]

theorem bit_clear_loop (n : Nat) (b : Bits) (i : Std.Usize) (hn : b.bits.val.length - i.val = n)
    (hb : ∀ p < i.val, b.bits.val[p]! = false) :
    fixedbitset.FixedBitSet.clear_loop b i ⦃ v => v.val.length = b.bits.val.length ∧
      ∀ p < v.val.length, v.val[p]! = false ⦄ := by
  induction n generalizing b i with
  | zero =>
    unfold fixedbitset.FixedBitSet.clear_loop
    simp only []
    rw [ite_eq_right (show ¬ i < b.bits.len by scalar_tac)]
    simp only [WP.spec_ok]
    exact ⟨trivial, fun p hp => hb p (by omega)⟩
  | succ n ih =>
    unfold fixedbitset.FixedBitSet.clear_loop
    simp only []
    rw [ite_eq_left (show i < b.bits.len by scalar_tac)]
    have hi : i.val < b.bits.val.length := by omega
    step as ⟨y, back, hy, hback⟩
    step as ⟨i2, hi2⟩
    subst hback
    apply WP.spec_mono (ih { bits := b.bits.set i false } i2 (by simp; omega) (by
      intro p hp
      dsimp only
      rw [bget_set' _ _ _ _ hi]
      split
      · rfl
      · exact hb p (by omega)))
    rintro v ⟨h1, h2⟩
    exact ⟨by rw [h1]; simp, h2⟩

theorem bit_clear_ok (b : Bits) :
    ∃ b', fixedbitset.FixedBitSet.clear b = .ok b' ∧
      b'.bits.val.length = b.bits.val.length ∧ ∀ p, bit b' p = false := by
  obtain ⟨v, e, h1, h2⟩ := exists_of_spec (bit_clear_loop _ b 0#usize rfl (by
    intro p hp; exact absurd hp (Nat.not_lt_zero p)))
  refine ⟨{ bits := v }, ?_, h1, fun p => ?_⟩
  · unfold fixedbitset.FixedBitSet.clear
    simp only [e, Std.bind_ok]
  · rw [bit_eq]
    by_cases hp : p < v.val.length
    · simp only [h2 p hp, Bool.and_false]
    · simp [hp]

/-- `FixedBitSet::new`, `clear` and `grow`: what `DecoderWork::reset` runs on a new set. -/
theorem bit_new_ok (n : Std.Usize) :
    ∃ b0 b1 b2, fixedbitset.FixedBitSet.new = .ok b0 ∧ fixedbitset.FixedBitSet.clear b0 = .ok b1 ∧
      ((do let i2 ← fixedbitset.FixedBitSet.len b1
           if i2 < n then fixedbitset.FixedBitSet.grow b1 n else .ok b1) : RustM Bits) = .ok b2 ∧
      b2.bits.val.length = n.val ∧ ∀ p, bit b2 p = false := by
  obtain ⟨b1, e1, h1, h2⟩ := bit_clear_ok { bits := alloc.vec.Vec.new Bool }
  have h1' : b1.bits.val.length = 0 := by rw [h1]; simp
  have hnil : b1.bits.val = [] := List.eq_nil_of_length_eq_zero h1'
  have hl : b1.bits.len.val = 0 := by simpa using h1'
  refine ⟨{ bits := alloc.vec.Vec.new Bool }, b1, ?_⟩
  by_cases hn : n.val = 0
  · refine ⟨b1, rfl, e1, ?_, by omega, h2⟩
    unfold fixedbitset.FixedBitSet.len
    simp only [Std.bind_ok]
    rw [ite_eq_right (show ¬ b1.bits.len < n by scalar_tac)]
  · obtain ⟨v, e, hv⟩ := exists_of_spec
      (alloc.vec.Vec.resize_spec core.clone.CloneBool b1.bits n false rfl)
    have hv' : v.val = List.replicate n.val false := by
      rw [hv, hnil, List.resize_eq]
      simp
    refine ⟨{ bits := v }, rfl, e1, ?_, by simp [hv'], fun p => ?_⟩
    · unfold fixedbitset.FixedBitSet.len fixedbitset.FixedBitSet.grow
      simp only [Std.bind_ok]
      rw [ite_eq_left (show b1.bits.len < n by scalar_tac),
        ite_eq_left (show n > b1.bits.len by scalar_tac), e]
      simp only [Std.bind_ok]
    · rw [bit_eq]
      dsimp only
      rw [hv']
      by_cases hp : p < n.val
      · rw [getElem!_pos _ _ (by simpa using hp)]
        simp
      · simp [hp]

/-- The model's flags read the same bits. -/
theorem flags_received (b : Bits) (i : Std.Usize) :
    low.RInst.received (flagsOf b) i = .ok (bit b i.val) :=
  ok_of_spec (low.received.spec (flagsOf b) i)

/-! ## Powers of two -/

theorem next_pow2_ok (n : Std.Usize) (h : n.val ≤ 65536) :
    ∃ c : Std.Usize, core.num.Usize.next_power_of_two n = .ok c ∧ c.val = np2 n.val ∧
      formal.environment.model.schedule.next_power_of_two n = .ok c := by
  have hn : n.val.nextPowerOfTwo = np2 n.val := by
    rw [Nat.nextPowerOfTwo_eq_iff]
    refine ⟨le_np2 _, pow_two_is _, fun k h1 h2 => ?_⟩
    have h3 := (Nat.isPowerOfTwo'_iff k).2 h2
    obtain ⟨j, hj⟩ : ∃ j, k = 2 ^ j :=
      ⟨k.log2, by simpa [Nat.isPowerOfTwo', eq_comm] using h3⟩
    subst hj
    exact low.np2_le_of_le_pow _ _ h1
  have hle : np2 n.val ≤ 65536 := low.np2_le_of_le_pow _ 16 h
  obtain ⟨c, hc, hcv⟩ := exists_of_spec (low.next_power_of_two.spec n h)
  refine ⟨c, ?_, hcv, hc⟩
  unfold core.num.Usize.next_power_of_two UScalar.tryMk UScalar.tryMkOpt
  rw [hn, ← hcv, dite_eq_left (by scalar_tac)]
  simp
  apply UScalar.eq_of_val_eq
  simp

end
end
end commonware_cryptography.reed_solomon.production
