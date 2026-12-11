import Mathlib

/-!
# Smooth kernels for positive roots of smoothing operators

MathOverflow question by Liviu Nicolaescu, https://mathoverflow.net/questions/423746

This states the first question, about the roots of a smoothing operator. The
manifold is compact, smooth, and without boundary. Its volume measure is given
in each chart by a smooth strictly positive density against Lebesgue measure.
In positive dimension these are precisely the measures arising as Riemannian
volumes, since a smooth positive change of density can be realized by rescaling
a smooth metric. In dimension zero the chart condition allows positive weights
on a finite discrete space, where all kernels are smooth.

The kernel in the hypothesis is real, smooth on the product manifold, symmetric,
and pointwise nonnegative. It represents the bounded operator on real `L²` by a
Lebesgue integral for almost every output point. Compactness and finiteness of
the measure ensure that a smooth kernel times an `L²` function is integrable
in the input variable. Positivity of the operator is a separate hypothesis.
For each positive integer `n`, its positive `n`th operator root is characterized
by positivity and the operator power equation. The conclusion requires a smooth
real kernel for that root.
-/

namespace OMA.S_mo_423746

open MeasureTheory
open scoped ContDiff ENNReal Manifold

universe u

private def HasSmoothPositiveDensity (d : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ x : M,
    let c := chartAt (EuclideanSpace ℝ (Fin d)) x
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable ρ ∧ ContDiffOn ℝ ∞ ρ c.target ∧ (∀ y ∈ c.target, 0 < ρ y) ∧
      Measure.map c (μ.restrict c.source) =
        (volume.withDensity (fun y => ENNReal.ofReal (ρ y))).restrict c.target

private def HasKernel {M : Type u} [MeasurableSpace M] (μ : Measure M)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : M × M → ℝ) : Prop :=
  ∀ f : Lp ℝ 2 μ, (fun x => A f x) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂μ

theorem main :
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓡 d) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) [IsFiniteMeasure μ],
      HasSmoothPositiveDensity d μ →
      ∀ (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : M × M → ℝ),
        A.IsPositive → ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓘(ℝ, ℝ)) ∞ K →
        (∀ x y, K (x, y) = K (y, x)) → (∀ x y, 0 ≤ K (x, y)) → HasKernel μ A K →
        ∀ n : ℕ, 0 < n →
          ∃ (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (J : M × M → ℝ),
            B.IsPositive ∧ B ^ n = A ∧ ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓘(ℝ, ℝ)) ∞ J ∧
              HasKernel μ B J := by
  sorry

end OMA.S_mo_423746
