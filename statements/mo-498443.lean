import Mathlib

/-!
# Entire nonvanishing characteristic function implies quasi-infinite divisibility?

Source: https://mathoverflow.net/questions/498443
Credit: @bufoproover

Is every Borel probability distribution μ on ℝ whose characteristic function
extends to an entire function with no zeros anywhere in ℂ quasi-infinitely
divisible? The extension must be complex differentiable on all of ℂ and agree
with the characteristic function at every real argument.

A probability distribution ν is infinitely divisible if, for each positive
integer n, there is a probability distribution κ on ℝ whose n-fold additive
convolution with itself is ν. The zeroth convolution power is the point mass
at 0. Quasi-infinite divisibility of μ means that there exist two infinitely
divisible probability distributions ν₁ and ν₂ on ℝ such that the additive
convolution of μ with ν₁ equals ν₂. No restriction on the support of μ is imposed.
-/

namespace OMA.S_mo_498443

open MeasureTheory

noncomputable def convolutionPower (κ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => Measure.conv (convolutionPower κ n) κ

def InfinitelyDivisible (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ κ : ProbabilityMeasure ℝ,
    convolutionPower (κ : Measure ℝ) n = (ν : Measure ℝ)

def QuasiInfinitelyDivisible (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ ν₁ ν₂ : ProbabilityMeasure ℝ,
    InfinitelyDivisible ν₁ ∧ InfinitelyDivisible ν₂ ∧
      Measure.conv (μ : Measure ℝ) (ν₁ : Measure ℝ) = (ν₂ : Measure ℝ)

theorem main :
    ∀ μ : ProbabilityMeasure ℝ,
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ t : ℝ, F (Complex.ofReal t) = charFun (μ : Measure ℝ) t) ∧
        (∀ z : ℂ, F z ≠ 0)) →
      QuasiInfinitelyDivisible μ := by
  sorry

end OMA.S_mo_498443
