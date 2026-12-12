import Mathlib

/-!
# Σ (2^(1/n) − 1) diverges

The question: is `Σ_{n ≥ 1} (2^{1/n} − 1)` convergent or divergent? Divergent. Stated with the index shifted to `n + 1` (`n ≥ 0`): `n ↦ 2^{1/(n+1)} − 1` is not summable. Since `2^t = e^{t ln 2} ≥ 1 + t ln 2`, each term is at least `ln 2/(n + 1)`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/373958
-/

namespace OMA.S_mse_373958

theorem main : ¬ Summable (fun n : ℕ => (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) - 1) := by
  sorry

end OMA.S_mse_373958
