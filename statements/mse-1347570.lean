import Mathlib

/-!
# Closed form for t_{n+1} = t_n(t_n - 2) with t_1 = 4

The question asks for a closed form of the sequence with `t_1 = 4` and `t_{n+1} = t_n(t_n - 2)`.
Formalized here: `t_n = 1 + φ^{2^n} + ψ^{2^n}` for every `n ≥ 1`, where `φ = (1+√5)/2` is the golden ratio and `ψ = (1-√5)/2` its conjugate.

Source: https://math.stackexchange.com/questions/1347570
-/

namespace OMA.S_mse_1347570

theorem main : ∀ t : ℕ → ℝ, t 1 = 4 → (∀ n : ℕ, 1 ≤ n → t (n + 1) = t n * (t n - 2)) → ∀ n : ℕ, 1 ≤ n → t n = 1 + Real.goldenRatio ^ (2 ^ n) + Real.goldenConj ^ (2 ^ n) := by
  sorry

end OMA.S_mse_1347570
