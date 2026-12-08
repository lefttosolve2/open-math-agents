import Mathlib

/-!
# An inequality of KL Divergence for two different distributions passing through a same channel

Source: https://mathoverflow.net/questions/370686
Credit: @bufoproover

Let `X` have a probability mass function on a discrete alphabet `𝒳`, which
need not be finite. Conditional on `X`, draw `X₁` and `X₂` independently
from their respective conditional mass functions on `𝒳`. Independently
of `X` and these draws, set `Z = X₁` with probability `λ` and `Z = X₂`
with probability `1 - λ`. Thus the law of `Z` is the mixture of the
marginal laws of `X₁` and `X₂` with these weights.

Pass `X` and `Z` through the same channel `K` to obtain `Y₁` and `Y₂`,
respectively. The conditional output laws are represented by a Markov
kernel on an arbitrary measurable output space. The output marginals
are the sums of the conditional output laws `K x` weighted by `p_X(x)`
and `p_Z(x)`, respectively, over `x ∈ 𝒳`. In the second sum, the mass
of `Z` is evaluated at the same input as the kernel.

For every such input law and choice of channels, can one choose a real
`λ ∈ [0, 1]`, with both endpoints allowed, such that
`D(K Z ‖ law(Y₂)) ≤ D(K X ‖ law(Y₁))`? The source does not specify how
to compare these conditional divergences. Here the displayed inequality
compares them as random variables, almost surely under the joint law of
`(X, Z)` from the stated sampling procedure, rather than comparing their
input averages. The divergences use natural logarithms and may be `+∞`.
-/

namespace OMA.S_mo_370686

open MeasureTheory ProbabilityTheory InformationTheory

theorem main :
    ∀ {α : Type*} {β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
      [MeasurableSpace β] (pX : PMF α) (p₁ p₂ : α → PMF α)
      (K : Kernel α β) [IsMarkovKernel K],
      ∃ w ∈ Set.Icc (0 : ℝ) 1,
        let joint : PMF (α × (α × α)) :=
          pX.bind fun x =>
            (p₁ x).bind fun x₁ =>
              PMF.map (fun x₂ => (x, (x₁, x₂))) (p₂ x)
        let μ : Measure (α × (α × α)) := joint.toMeasure
        let ρ : Measure (α × α) :=
          ENNReal.ofReal w • Measure.map (fun t : α × (α × α) => (t.1, t.2.1)) μ +
            ENNReal.ofReal (1 - w) •
              Measure.map (fun t : α × (α × α) => (t.1, t.2.2)) μ
        let pZ : Measure α := Measure.map Prod.snd ρ
        let pY₁ : Measure β := pX.toMeasure.bind (fun x => K x)
        let pY₂ : Measure β := pZ.bind (fun z => K z)
        ∀ᵐ t ∂ρ, klDiv (K t.2) pY₂ ≤ klDiv (K t.1) pY₁ := by
  sorry

end OMA.S_mo_370686
