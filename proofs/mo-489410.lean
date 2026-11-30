import OMAStatements.S_mo_489410
import Mathlib.Tactic.FinCases

-- For a multiplicative f : M₂(ℂ) → ℂ with f 0 = 0: f E₁₁ = f (E₁₂ E₂₁) = f (E₂₁ E₁₂) = f E₂₂ and
-- f E₁₁ f E₂₂ = f (E₁₁ E₂₂) = 0, so f E₁₁ = 0.

namespace OMA.P489410

theorem key (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hmul : ∀ x y, f (x * y) = f x * f y)
    (h0 : f 0 = 0) : f (Matrix.single 0 0 1) = 0 := by
  have e1 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.single 0 1 1 * Matrix.single 1 0 1 := by simp
  have e2 : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.single 1 0 1 * Matrix.single 0 1 1 := by simp
  have e3 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 1 1 = 0 := by
    simp
  have h11 : f (Matrix.single 0 0 1) = f (Matrix.single 1 1 1) := by
    rw [e1, e2, hmul, hmul, mul_comm]
  have hsq : f (Matrix.single 0 0 1) * f (Matrix.single 0 0 1) = 0 := by
    calc f (Matrix.single 0 0 1) * f (Matrix.single 0 0 1)
        = f (Matrix.single 0 0 1) * f (Matrix.single 1 1 1) := by rw [← h11]
      _ = 0 := by rw [← hmul, e3, h0]
  exact mul_self_eq_zero.1 hsq

end OMA.P489410

open OMA.P489410 in
theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  refine ⟨fun ψ h => ?_, fun π h => ?_⟩
  · have hd : Matrix.diagonal ![(1 : ℂ), 0] = Matrix.single 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    have := key ψ (map_mul ψ) (map_zero ψ)
    rw [← hd, h 1 0] at this
    exact one_ne_zero this
  · have := key π (map_mul π) (map_zero π)
    rw [h 1] at this
    exact one_ne_zero this
