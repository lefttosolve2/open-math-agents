import Mathlib

/-!
# Convergence rate for products of stochastic matrices

The question asks for an upper bound on the convergence rate of a time-varying system
`x (t + 1) = A (t + 1) x t` in terms of the minimum second eigenvalue of its stochastic
matrices. The answer explains that such a bound is generally impossible without additional
assumptions, and gives a pair of matrices whose product is the averaging matrix.

Claim formalized: for all real `a` and `b`, `A a * B b = E`, where `E` is the
3×3 matrix with all entries `1/3`.

Source: https://mathoverflow.net/questions/119025
-- Credit: @max-otc
-/

namespace OMA.S_mo_119025

noncomputable def A (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3 + a ^ 2, 1 / 3 - a ^ 2, 1 / 3;
     1 / 3 - a ^ 2, 1 / 3 + a ^ 2, 1 / 3;
     1 / 3, 1 / 3, 1 / 3]

noncomputable def B (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3 + 1 / 4 * b ^ 2, 1 / 3 + 1 / 4 * b ^ 2, 1 / 3 - 1 / 2 * b ^ 2;
     1 / 3 + 1 / 4 * b ^ 2, 1 / 3 + 1 / 4 * b ^ 2, 1 / 3 - 1 / 2 * b ^ 2;
     1 / 3 - 1 / 2 * b ^ 2, 1 / 3 - 1 / 2 * b ^ 2, 1 / 3 + b ^ 2]

noncomputable def E : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 1 / 3, 1 / 3;
     1 / 3, 1 / 3, 1 / 3;
     1 / 3, 1 / 3, 1 / 3]

theorem main : ∀ a b : ℝ, A a * B b = E := by
  sorry

end OMA.S_mo_119025
