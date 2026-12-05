import OMAStatements.S_mse_1528191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1528191.main := by
  intro x y z hy hz hxz h1 h2
  have e3 : x = (x / y) * y := (div_mul_cancel₀ x hy).symm
  have e2 : x + y = (x / y) * z := by rw [← h2, div_mul_cancel₀ _ hz]
  have e1 : y = (x / y) * (x - z) := by rw [← h2, ← h1, div_mul_cancel₀ _ hxz]
  generalize x / y = t at e1 e2 e3
  have h4 : (2 - t) * (x + y) = 0 := by linear_combination e1 + e2 + e3
  have hxy : x + y ≠ 0 := by
    intro h
    have h5 : t * z = 0 := by rw [← e2, h]
    rcases mul_eq_zero.mp h5 with h6 | h6
    · rw [h6, zero_mul] at e3
      apply hy
      linarith
    · exact hz h6
  have ht : t = 2 := by
    rcases mul_eq_zero.mp h4 with h6 | h6
    · linarith
    · exact absurd h6 hxy
  subst ht
  exact ⟨y / 2, by linarith, by linarith, by linarith⟩
