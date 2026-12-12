import Mathlib

/-!
# Σ_{i=1}^{n} i · i! = (n+1)! − 1

The question asks to prove by induction that `Σ_{i=1}^{n} i(i!) = (n+1)! − 1`.
Formalized here over the naturals for every `n` (the subtraction is exact since `(n+1)! ≥ 1`).

Source: https://math.stackexchange.com/questions/743085
-/

namespace OMA.S_mse_743085

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * Nat.factorial i = Nat.factorial (n + 1) - 1 := by
  sorry

end OMA.S_mse_743085
