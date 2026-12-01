import OMAStatements.S_mo_107981
import Mathlib

open OMA.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hd
  have h2 : 2 * q * s ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hqs.ne'
  have h4 : 4 * q * s ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero four_ne_zero hqs.ne'
  have root : ∀ e : ℝ, e ^ 2 = 1 - 4 * p * q * s ^ 2 →
      (1 + e) / (2 * q * s) = p * s + q * s * ((1 + e) / (2 * q * s)) ^ 2 := by
    intro e he
    have hX : (1 + e) / (2 * q * s) * (2 * q * s) = 1 + e := div_mul_cancel₀ _ h2
    apply mul_left_cancel₀ h4
    linear_combination (-1 : ℝ) * he - ((1 + e) / (2 * q * s) * (2 * q * s) + e - 1) * hX
  have hd2 : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hd
  have hdn := Real.sqrt_nonneg (1 - 4 * p * q * s ^ 2)
  refine ⟨?_, root _ hd2, ?_⟩
  · have := root (-Real.sqrt (1 - 4 * p * q * s ^ 2)) (by rw [neg_sq]; exact hd2)
    rwa [← sub_eq_add_neg] at this
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
