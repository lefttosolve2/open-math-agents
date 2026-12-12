import Mathlib

/-!
# 1! + 2! + ... + n! ≤ (n + 1)!

The question asks for an induction proof of `1! + 2! + ... + n! ≤ (n + 1)!`.
Formalized here: the sum of `(k+1)!` for `k < n` is at most `(n+1)!`.

Source: https://math.stackexchange.com/questions/907401
-/

namespace OMA.S_mse_907401

theorem main : ∀ n : ℕ, Finset.sum (Finset.range n) (fun k => Nat.factorial (k + 1)) ≤ Nat.factorial (n + 1) := by
  sorry

end OMA.S_mse_907401
