import Mathlib

/-!
# The set of 2^n/3^k with n ≤ k has supremum 1 and infimum 0

The question takes `A = {2^n / 3^k : n, k ∈ ℕ, n ≤ k}` and asks to prove `sup A = 1` and `inf A = 0`.
Formalized here over `ℝ` with `ℕ` including `0` (as the question uses `n = k = 0`), stated as `IsLUB` and `IsGLB`.

Source: https://math.stackexchange.com/questions/1137847
-/

namespace OMA.S_mse_1137847

theorem main : IsLUB {x : ℝ | ∃ n k : ℕ, n ≤ k ∧ x = 2 ^ n / 3 ^ k} 1 ∧ IsGLB {x : ℝ | ∃ n k : ℕ, n ≤ k ∧ x = 2 ^ n / 3 ^ k} 0 := by
  sorry

end OMA.S_mse_1137847
