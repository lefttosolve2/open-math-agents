import Mathlib

/-!
# If f is continuous on [0, 1] and ∫₀ˣ f = ∫ₓ¹ f for all x, then f = 0 on [0, 1]

The question: `f : [0, 1] → ℝ` is continuous and `∫₀ˣ f = ∫ₓ¹ f` for every `x ∈ [0, 1]`; show `f(x) = 0` on `[0, 1]`. Here `f : ℝ → ℝ` is continuous on `[0, 1]`, and only its values there are used. At `x = 0`, `∫₀¹ f = 0`, so `F(x) = ∫₀ˣ f = ∫₀¹ f − F(x)` gives `F = 0` on `[0, 1]`. At interior points `F′ = f`, so `f = 0` on `(0, 1)`, and continuity gives the endpoints.

Source: https://math.stackexchange.com/questions/3793892
-/

namespace OMA.S_mse_3793892

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, f t = ∫ t in x..1, f t) → ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  sorry

end OMA.S_mse_3793892
