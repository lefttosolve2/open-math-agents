import Mathlib

/-!
# ∑_{k=0}^{n} C(k+1, k) = C(n+2, n)

The question: prove `∑_{k=0}^{n} C(k+1, k) = C(n+2, n)`. By induction on `n`: the step is Pascal’s rule `C(n+3, n+1) = C(n+2, n) + C(n+2, n+1)`.

Source: https://math.stackexchange.com/questions/2706724
-/

namespace OMA.S_mse_2706724

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.choose (k + 1) k = Nat.choose (n + 2) n := by
  sorry

end OMA.S_mse_2706724
