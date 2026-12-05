import OMAStatements.S_mo_254545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by

  intro a τ ξ ha
  refine ⟨?_, by ring⟩
  intro h
  have h2 : 0 ≤ -a * ξ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have hτ : τ ^ 2 = 0 := by nlinarith [sq_nonneg τ]
  have hξ : -a * ξ ^ 2 = 0 := by nlinarith
  have hξ2 : ξ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hξ with h3 | h3
    · linarith
    · exact h3
  exact ⟨(pow_eq_zero_iff (by norm_num)).mp hτ, (pow_eq_zero_iff (by norm_num)).mp hξ2⟩
