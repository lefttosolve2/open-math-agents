import Mathlib

/-!
# sum_{b=0}^{n-1} b C(n+1-b, 2) = C(n+2, 4)

The question asks to prove `∑_{b=0}^{n-1} b·C(n+1-b, 2) = C(n+2, 4)`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/3774065
-/

namespace OMA.S_mse_3774065

theorem main : ∀ n : ℕ, ∑ b ∈ Finset.range n, b * (n + 1 - b).choose 2 = (n + 2).choose 4 := by
  sorry

end OMA.S_mse_3774065
