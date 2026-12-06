import Mathlib

/-!
# k² < k! for k ≥ 4

The question: prove by induction that the statement `k! > k²` is true for `k ≥ 4`, the inductive step being `(k + 1)! > (k + 1)²`. Base case `4! = 24 > 16`. Step: from `k² < k!` and `k + 1 ≤ k²` get `k + 1 < k!`, so `(k + 1)² < (k + 1)(k + 2) ≤ (k + 1)·k! = (k + 1)!`.

Source: https://math.stackexchange.com/questions/1642178
-/

namespace OMA.S_mse_1642178

theorem main : ∀ k : ℕ, 4 ≤ k → k ^ 2 < Nat.factorial k := by
  sorry

end OMA.S_mse_1642178
