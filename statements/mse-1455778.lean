import Mathlib

/-!
# sum_(i=1)^n i! * i = (n+1)! - 1

The question asks to prove `∑_{i=1}^{n} i! · i = (n+1)! - 1` by induction, from the base case `n = 1`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1455778
-/

namespace OMA.S_mse_1455778

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, i.factorial * i = (n + 1).factorial - 1 := by
  sorry

end OMA.S_mse_1455778
