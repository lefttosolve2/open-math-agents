import Mathlib

/-!
# A difficult integral which the Risch algorithm shows is not elementary

Source: https://mathoverflow.net/questions/195585
Credit: @marcusbuffett

For a positive real base, the integral is a combination of the entire
exponential integral with the sign convention E(z) = ∫₀ᶻ (exp(t) − 1)/t dt.
The divided difference gives the removable value 1 at zero, so the same
formula works for positive, negative, and zero arguments of E.
-/

namespace OMA.S_mo_195585

noncomputable def expIntegral (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, dslope Real.exp 0 t

noncomputable def combination (a x : ℝ) : ℝ :=
  expIntegral (Real.log a * x) + a * expIntegral (-Real.log a * x)

theorem main :
    ∀ a δ : ℝ, 0 < a → 0 < δ → δ < 1 →
      (∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))) =
        combination a δ - combination a (1 - δ) - combination a 1 := by
  sorry

end OMA.S_mo_195585
