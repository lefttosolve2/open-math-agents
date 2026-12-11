import Mathlib

/-!
# Every n x n matrix is a root of a nonzero polynomial

The question asks how to show there is a nonzero polynomial `f` of degree at most `n` with `f(A) = 0` for an `n × n` matrix `A`.
Formalized here: for a real `n × n` matrix `A`, there is a nonzero polynomial `p` with `aeval A p = 0` (the characteristic polynomial).

Source: https://math.stackexchange.com/questions/125436
-/

namespace OMA.S_mse_125436

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), ∃ p : Polynomial ℝ, p ≠ 0 ∧ Polynomial.aeval A p = 0 := by
  sorry

end OMA.S_mse_125436
