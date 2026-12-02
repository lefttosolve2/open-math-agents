import Mathlib

/-!
# MathOverflow 13866: conditional expectations represented in the continuous dual

Source: https://mathoverflow.net/questions/13866
The question asks whether the linear operator on the continuous dual that represents
conditional expectations in the Gaussian example can be extended to general Borel
probability laws on products of Banach spaces. We use real Banach spaces as in the
continuous-function example. The conditioning sigma algebra is the supremum of the
pullbacks along continuous linear observations on the second factor. The equality is
almost sure for each integrable continuous linear observation of the product, including
evaluation maps when the factors are spaces of continuous functions. The requested
operator is linear on the continuous dual, with continuity of the operator itself
described as desirable.
The question had no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_13866

open MeasureTheory

abbrev secondSigma (E₁ E₂ : Type) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    MeasurableSpace (E₁ × E₂) :=
  ⨆ φ : E₂ →L[ℝ] ℝ, MeasurableSpace.comap (fun z : E₁ × E₂ => φ z.2) (borel ℝ)

theorem main : ∀ (E₁ E₂ : Type) [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [CompleteSpace E₁] [CompleteSpace E₂],
    letI : MeasurableSpace (E₁ × E₂) := borel (E₁ × E₂)
    ∀ (μ : Measure (E₁ × E₂)) [IsProbabilityMeasure μ],
      ∃ P : ((E₁ × E₂) →L[ℝ] ℝ) →ₗ[ℝ] ((E₁ × E₂) →L[ℝ] ℝ),
        ∀ φ : (E₁ × E₂) →L[ℝ] ℝ, Integrable (⇑φ) μ →
          μ[⇑φ | secondSigma E₁ E₂] =ᵐ[μ] ⇑(P φ) := by
  sorry

end OMA.S_mo_13866
