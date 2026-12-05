import Mathlib

/-!
# ∑_{i=1}^n i!·i = (n+1)! - 1

The question asks to prove by induction that `∑_{i=1}^n i!·i = (n+1)! - 1` for all natural `n`.
Formalized in ℤ so the subtraction is exact.

Source: https://math.stackexchange.com/questions/813940
-/

namespace OMA.S_mse_813940

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, ((Nat.factorial i : ℤ) * (i : ℤ)) = (Nat.factorial (n + 1) : ℤ) - 1 := by
  sorry

end OMA.S_mse_813940
