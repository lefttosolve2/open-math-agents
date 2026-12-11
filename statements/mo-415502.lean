import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.S_mo_415502

open Filter MeasureTheory
open scoped Asymptotics Topology

/-!
Source: https://mathoverflow.net/questions/415502
Victor Ramos asks for pointwise tail recovery and whether a branch cut
is required for a nonzero power exponent. The counterexample uses a
rational transform with a double pole at minus I, and two representatives
of the same integrable function with different pointwise tails.
-/

noncomputable def transform (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))

noncomputable def profile (a ν t : ℝ) : ℂ :=
  (Real.exp (-a * t) * t ^ (-ν) : ℝ)

def hasExpansion (f : ℝ → ℂ) (C : ℂ) (a ν : ℝ) : Prop :=
  ∃ μ > (0 : ℝ), ∃ e : ℝ → ℂ,
    (e =O[atTop] (fun t : ℝ => t ^ (-μ))) ∧
    (∀ᶠ t in atTop, f t = C * profile a ν t * (1 + e t))

theorem main :
    ∃ f g : ℝ → ℂ, Integrable f ∧ Integrable g ∧
      (∀ w : ℝ, transform f w = transform g w) ∧
      (∀ w : ℝ, transform f w = -1 / ((w : ℂ) + Complex.I) ^ 2) ∧
      hasExpansion f 1 1 (-1) ∧
      (∀ (C : ℂ) (a ν : ℝ), C ≠ 0 → ¬ hasExpansion g C a ν) := by sorry

end OMA.S_mo_415502
