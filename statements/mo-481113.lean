import Mathlib

/-!
# Absolute continuity of Karhunen–Loève coefficients

https://mathoverflow.net/questions/481113

A sufficient condition stated in the question is that the square-summable vector
of coefficients has a law dominated by a nondegenerate Gaussian measure on ℓ².
Then every individual coefficient has a law absolutely continuous with respect
to Lebesgue measure. The argument applies to any measurable ℓ²-valued vector.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_481113

abbrev Coefficients := lp (fun _ : ℕ => ℝ) 2

noncomputable instance : MeasurableSpace Coefficients := borel Coefficients
instance : BorelSpace Coefficients := ⟨rfl⟩

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → Coefficients) (G : Measure Coefficients) [IsGaussian G],
    Measurable ξ →
    (∀ L : Coefficients →L[ℝ] ℝ, L ≠ 0 → 0 < Var[L; G]) →
    P.map ξ ≪ G →
    ∀ k : ℕ, P.map (fun ω => ξ ω k) ≪ volume := by
  sorry

end OMA.S_mo_481113
