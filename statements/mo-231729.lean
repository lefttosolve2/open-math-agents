import Mathlib

/-!
# Interchanging integrals and continuous linear forms in an RKHS
Source: https://mathoverflow.net/questions/231729

Berlinet and Thomas-Agnan state that for a bounded measurable reproducing kernel `K` the map
`x ↦ K(., x)` is Bochner integrable for every (signed) measure and that integrals and continuous
linear forms can be interchanged, but give no explicit requirements. The claim below makes the
requirements explicit for a finite measure `μ` (a signed measure is a difference of two finite
measures, and everything is linear in the measure): let `H` be a separable real reproducing kernel
Hilbert space (Mathlib's `RKHS`) on a measurable space `E` whose kernel `K(x, y)` is jointly
measurable and bounded. Then `x ↦ K(., x)` is Bochner integrable into `H`, the integral `I_μ`
satisfies `⟨f, I_μ⟩ = ∫ f dμ` for every `f` in `H` (so evaluation functionals, and more generally
all continuous linear forms, commute with the integral), and `I_μ(y) = ∫ K(y, x) dμ(x)`.
-/

open MeasureTheory RKHS
open scoped RealInnerProductSpace

namespace OMA.S_mo_231729

theorem main : ∀ {E : Type} [MeasurableSpace E] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [RKHS ℝ H E ℝ],
    Measurable (fun p : E × E => (kerFun (𝕜 := ℝ) H p.2 (1 : ℝ)) p.1) →
    ∀ (C : ℝ), (∀ x y : E, |(kerFun (𝕜 := ℝ) H y (1 : ℝ)) x| ≤ C) →
    ∀ (μ : Measure E) [IsFiniteMeasure μ],
      Integrable (fun x : E => kerFun (𝕜 := ℝ) H x (1 : ℝ)) μ ∧
      (∀ f : H, ∫ x, f x ∂μ = ⟪f, ∫ x, kerFun (𝕜 := ℝ) H x (1 : ℝ) ∂μ⟫) ∧
      (∀ y : E, (∫ x, kerFun (𝕜 := ℝ) H x (1 : ℝ) ∂μ) y =
        ∫ x, (kerFun (𝕜 := ℝ) H x (1 : ℝ)) y ∂μ) := by
  sorry

end OMA.S_mo_231729
