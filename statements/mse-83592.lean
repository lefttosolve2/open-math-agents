import Mathlib

/-!
# f in Z[x] with f(0), f(1) odd has no integer roots

The question asks to show that if `f(x) ∈ ℤ[x]` has `f(0)` and `f(1)` odd, then `f` has no integer roots.

Source: https://math.stackexchange.com/questions/83592
-/

namespace OMA.S_mse_83592

theorem main : ∀ f : Polynomial ℤ, Odd (f.eval 0) → Odd (f.eval 1) → ∀ n : ℤ, f.eval n ≠ 0 := by
  sorry

end OMA.S_mse_83592
