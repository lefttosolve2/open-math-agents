import OMAStatements.S_mo_216166
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  intro bracket
  have hC2 : (Polynomial.C (2:ℂ)) = 2 := map_ofNat Polynomial.C 2
  refine ⟨?_, ?_, ?_⟩
  · show (1 : Polynomial ℂ) * Polynomial.derivative Polynomial.X
      - Polynomial.X * Polynomial.derivative (1 : Polynomial ℂ) = 1
    simp
  · show (Polynomial.X : Polynomial ℂ) * Polynomial.derivative (Polynomial.X ^ 2)
      - Polynomial.X ^ 2 * Polynomial.derivative Polynomial.X = Polynomial.X ^ 2
    rw [Polynomial.derivative_X_sq, Polynomial.derivative_X, hC2]
    ring
  · show (1 : Polynomial ℂ) * Polynomial.derivative (Polynomial.X ^ 2)
      - Polynomial.X ^ 2 * Polynomial.derivative (1 : Polynomial ℂ) = 2 * Polynomial.X
    rw [Polynomial.derivative_X_sq, Polynomial.derivative_one, hC2]
    ring
