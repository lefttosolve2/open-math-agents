import Mathlib

/-!
# 1(1!) + 2(2!) + ... + n(n!) = (n+1)! - 1

The question asks to prove by mathematical induction that `1(1!) + 2(2!) + ⋯ + n(n!) = (n+1)! - 1`, from the basis step `n = 1`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/301615
-/

namespace OMA.S_mse_301615

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, i * i.factorial = (n + 1).factorial - 1 := by
  sorry

end OMA.S_mse_301615
