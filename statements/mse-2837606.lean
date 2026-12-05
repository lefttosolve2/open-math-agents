import Mathlib

/-!
# If p ∈ ℤ[x], p(2) = p(−2) = 2 and p(100) < 0 then p(100) < −1000

The question asks: let `p(x) ∈ ℤ[x]` with `p(2) = p(−2) = 2` and `p(100) < 0`; prove that `p(100) < −1000`.

Source: https://math.stackexchange.com/questions/2837606
-/

namespace OMA.S_mse_2837606

theorem main : ∀ p : Polynomial ℤ, p.eval 2 = 2 → p.eval (-2) = 2 → p.eval 100 < 0 → p.eval 100 < -1000 := by
  sorry

end OMA.S_mse_2837606
