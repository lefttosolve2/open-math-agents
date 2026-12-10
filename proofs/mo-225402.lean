import OMAStatements.S_mo_225402

namespace OMA.Helpers

open OMA.S_mo_225402

theorem mo225402_shift {n : ℕ} [NeZero n] (B : ZMod n → ℂ) (c k : ZMod n) :
    ∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) * B (x + c) =
      ZMod.stdAddChar (c * k) * ∑ z : ZMod n, ZMod.stdAddChar (-(z * k)) * B z := by
  rw [← (Equiv.subRight c).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  have : -((z - c) * k) = c * k + -(z * k) := by ring
  rw [this, AddChar.map_add_eq_mul]
  ring

theorem mo225402_sign {n : ℕ} (s : Bool) (y k : ZMod n) :
    signedIndex s y * k = -(y * -(signedIndex s k)) := by
  cases s <;> simp [signedIndex]

theorem mo225402_main {n : ℕ} [NeZero n] (a b : Bool → ZMod n → ℂ) (s : Bool) (k : ZMod n) :
    ZMod.dft (correlation a b s) k =
      ∑ t : Bool, (ZMod.dft (a t) (-(signedIndex s k)) * ZMod.dft (b (Bool.xor s t)) k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, correlation]
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := mo225402_shift (b (Bool.xor s t)) (signedIndex s y) k
  have e : ∀ x : ZMod n, ZMod.stdAddChar (-(x * k)) * (a t y * b (Bool.xor s t) (x + signedIndex s y))
      = a t y * (ZMod.stdAddChar (-(x * k)) * b (Bool.xor s t) (x + signedIndex s y)) := by
    intro x; ring
  simp only [e]
  rw [← Finset.mul_sum, h, mo225402_sign]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n _ a b s k
  exact OMA.Helpers.mo225402_main a b s k
