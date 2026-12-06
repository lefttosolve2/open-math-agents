import OMAStatements.S_mse_1715415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1715415.main := by
  intro f _ hm hex x hx
  obtain ⟨x0, hx0⟩ := hex
  have h1 : f 1 = 1 := by
    have e := hm x0 1
    rw [mul_one] at e
    have h : f x0 * (f 1 - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hx0
    · linarith
  have hnz : ∀ y, y ≠ 0 → f y ≠ 0 := by
    intro y hy h
    have e := hm y y⁻¹
    rw [mul_inv_cancel₀ hy, h1, h, zero_mul] at e
    norm_num at e
  have hsq : f x = f (Real.sqrt x) ^ 2 := by
    rw [sq, ← hm, Real.mul_self_sqrt hx.le]
  rw [hsq]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hnz _ (Real.sqrt_pos.mpr hx).ne')))
