import Mathlib

/-!
# ∑_{k=0}^{n} C(n+k, k)/2^k = 2^n

The question: show that `∑_{k=0}^{n} C(n+k, k)/2^k = 2^n` for every nonnegative integer `n`. Stated over `ℚ`. Proof by induction: with `T = ∑_{k=0}^{n} C(n+1+k, k)/2^k`, Pascal's rule gives `T = S(n) + (T − C(2n+1, n)/2^n)/2`, and `C(2n+2, n+1) = 2·C(2n+1, n)` then gives `S(n+1) = 2·S(n)`.

Source: https://math.stackexchange.com/questions/1874816
-/

namespace OMA.S_mse_1874816

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + k) k : ℚ) / 2 ^ k = 2 ^ n := by
  sorry

end OMA.S_mse_1874816
