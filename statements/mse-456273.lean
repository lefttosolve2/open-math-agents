import Mathlib

/-!
# The numbers below n and coprime to n add up to nφ(n)/2

The question: for `n > 1`, is the sum of the positive integers less than `n` and relatively prime to `n` equal to `(n/2)φ(n)`? Yes. Stated without division as `2 · ∑ = n · φ(n)`, the sum running over `k < n` with `gcd(n, k) = 1` (for `n > 1` this leaves out `k = 0`). The map `k ↦ n − k` permutes these `k`, so twice the sum is `∑ n = n · φ(n)`.

Source: https://math.stackexchange.com/questions/456273
-/

namespace OMA.S_mse_456273

theorem main : ∀ n : ℕ, 1 < n → 2 * ∑ k ∈ (Finset.range n).filter (Nat.Coprime n), k = n * Nat.totient n := by
  sorry

end OMA.S_mse_456273
