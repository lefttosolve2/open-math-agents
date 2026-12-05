import Mathlib

/-!
# sum_(i=1)^n a_i = sum_(i=2)^(n+1) a_(i-1)

The question asks to show `∑_{i=1}^{n} a_i = ∑_{i=2}^{n+1} a_{i-1}` for all `n ∈ ℕ` and reals `a_1, a_2, …`.
Formalized here for every natural `n` and every real sequence `a`.

Source: https://math.stackexchange.com/questions/3023810
-/

namespace OMA.S_mse_3023810

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ), ∑ i ∈ Finset.Icc 1 n, a i = ∑ i ∈ Finset.Icc 2 (n + 1), a (i - 1) := by
  sorry

end OMA.S_mse_3023810
