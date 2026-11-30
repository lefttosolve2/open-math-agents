import Mathlib

namespace OMA.S_mo_247032

/-!
MathOverflow 247032, "Is multiplication by bounded, continuous functions bounded on BMO?"
(https://mathoverflow.net/questions/247032).

"I know that if f ∈ L^∞ then the multiplication operator φ ↦ φf is not bounded on BMO ...
But what happens if we assume f is also continuous to rule out counterexamples like this one?
Can we now say ‖φf‖_BMO ≤ ‖φ‖_BMO ‖f‖_{L^∞}?"

Formalization on the real line: `avg g a b` is the mean of `g` over `(a, b]`, and
`bmo g = sup_{a<b} (b-a)⁻¹ ∫_{(a,b]} |g - avg g a b|` (the BMO seminorm, as an extended real);
for a continuous `f` the `L^∞` norm is `sup_x |f x|`. `main` is the displayed inequality for every
locally integrable `φ` of finite BMO seminorm and every bounded continuous `f`. (The asker's edit
reports that the claim is false, as pointed out in the comments.)
-/

/-- The mean of `g` over `(a, b]`. -/
noncomputable def avg (g : ℝ → ℝ) (a b : ℝ) : ℝ := (b - a)⁻¹ * ∫ x in Set.Ioc a b, g x

/-- The BMO seminorm `sup_{a<b} (b-a)⁻¹ ∫_{(a,b]} |g - g_{(a,b]}|`. -/
noncomputable def bmo (g : ℝ → ℝ) : ENNReal :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b),
    ENNReal.ofReal (b - a)⁻¹ * ∫⁻ x in Set.Ioc a b, ‖g x - avg g a b‖ₑ

theorem main : ∀ φ f : ℝ → ℝ, MeasureTheory.LocallyIntegrable φ → bmo φ < ⊤ →
    Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    bmo (fun x => φ x * f x) ≤ bmo φ * ⨆ x, ‖f x‖ₑ := by
  sorry

end OMA.S_mo_247032
