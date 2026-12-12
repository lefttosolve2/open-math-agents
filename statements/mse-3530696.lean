import Mathlib

/-!
# If f > 0 is continuous with ∫₀¹ f = 1/3, then ∫₀ᶜ f = c − 1/2 for some c ∈ (0, 1)

The question: `f : [0, 1] → (0, ∞)` is continuous with `∫₀¹ f = 1/3`; prove there is `c ∈ (0, 1)` with `∫₀ᶜ f = c − 1/2`. Added: `f` is taken continuous on all of `ℝ` (a continuous function on `[0, 1]` extends to one). `g(c) = ∫₀ᶜ f − c + 1/2` is continuous with `g(0) = 1/2 > 0` and `g(1) = −1/6 < 0`; the intermediate value theorem gives a zero in `(0, 1)`.

Source: https://math.stackexchange.com/questions/3530696
-/

namespace OMA.S_mse_3530696

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) → ∫ t in (0 : ℝ)..1, f t = 1 / 3 → ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..c, f t = c - 1 / 2 := by
  sorry

end OMA.S_mse_3530696
