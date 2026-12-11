import Mathlib

/-!
# The group {m/2ⁿ : m, n ∈ ℤ} under addition is not cyclic

The question: prove that `G = {m/2ⁿ : m, n ∈ ℤ}` is not cyclic. `G` is taken as a subset of `(ℚ, +)`; being cyclic means some `g ∈ G` has every element of `G` an integer multiple of `g`. If `1 = a g` and `1/2^|a| = k g`, then `a = 2^|a| k` with `k ≠ 0`, so `|a| ≥ 2^|a| > |a|`.

Source: https://math.stackexchange.com/questions/2493895
-/

namespace OMA.S_mse_2493895

theorem main : ¬ ∃ g : ℚ, (∃ m n : ℤ, g = m / 2 ^ n) ∧ ∀ x : ℚ, (∃ m n : ℤ, x = m / 2 ^ n) → ∃ k : ℤ, x = k * g := by
  sorry

end OMA.S_mse_2493895
