import Mathlib

/-!
# Sum of (i+1)(i+1)! equals (n+2)! - 1

The question asks to prove `∑_{i=0}^n (i+1)·(i+1)! = (n+2)! - 1`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/2113656
-/

namespace OMA.S_mse_2113656

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (i + 1) * (i + 1).factorial = (n + 2).factorial - 1 := by
  sorry

end OMA.S_mse_2113656
