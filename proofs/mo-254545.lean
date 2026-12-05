import OMAStatements.S_mo_254545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have hp : 0 ≤ -a * ξ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have ht : τ ^ 2 = 0 := by nlinarith [sq_nonneg τ]
  have hx : -a * ξ ^ 2 = 0 := by nlinarith [sq_nonneg τ]
  have hx2 : ξ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hx with h0 | h0
    · exfalso
      linarith
    · exact h0
  exact ⟨by simpa using ht, by simpa using hx2⟩
