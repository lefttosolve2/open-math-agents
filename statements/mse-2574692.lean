import Mathlib

/-!
# If fⁿ = id for some n ≥ 1, then f is a bijection

The question: let `f : A → A` with `fⁿ = 1_A`, where `fⁿ` is the `n`-fold composite; prove `f` is a bijection. Here `n ≥ 1`. Writing `n = k + 1`, `fᵏ ∘ f = id` and `f ∘ fᵏ = id`, so `fᵏ` is a two-sided inverse of `f`.

Source: https://math.stackexchange.com/questions/2574692
-/

namespace OMA.S_mse_2574692

theorem main : ∀ (A : Type) (f : A → A) (n : ℕ), 1 ≤ n → f^[n] = id → Function.Bijective f := by
  sorry

end OMA.S_mse_2574692
