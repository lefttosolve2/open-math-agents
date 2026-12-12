import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Simultaneous vanishing of weighted cosine integrals on the circle

Source https://mathoverflow.net/questions/349838 by Leonardo.
Formalization and proof by @kimihiro64.
Related work on closed curves and moment conditions includes
L. Alese, Affine Subspaces of Curvature Functions from Closed Planar
Curves, https://arxiv.org/abs/2006.09678.

Represent functions on the circle by periodic real functions. The question
requires a nonzero function. The zeroth harmonic is necessary and a nonzero
constant suffices in both regularity classes.

There is also a nonconstant construction for every odd balanced phase.
Square the primitive of its cosine starting at zero. This one witness
annihilates every continuous complex test function, and the entire affine
line of phases through the given phase in that direction is balanced.
The extra oddness assumption applies only to the nonconstant construction.
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_349838

def period : ℝ := 2 * Real.pi

def phase (θ : ℝ → ℝ) (s : ℝ) : ℂ :=
  Complex.exp ((θ s : ℂ) * Complex.I)

def Balanced (θ : ℝ → ℝ) : Prop :=
  (∫ s in (0 : ℝ)..period, phase θ s) = 0

def Cancels (θ f : ℝ → ℝ) : Prop :=
  ∀ h : ℕ, (∫ s in (0 : ℝ)..period, phase θ s * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0

def primitive (θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, Real.cos (θ s)

def witness (θ : ℝ → ℝ) (x : ℝ) : ℝ := (primitive θ x) ^ 2

theorem main :
    ∀ θ : ℝ → ℝ, Function.Periodic θ period → ContDiff ℝ ∞ θ →
    ((∃ f : ℝ → ℝ, Function.Periodic f period ∧ ContDiff ℝ ∞ f ∧
      f ≠ 0 ∧ Cancels θ f) ↔ Balanced θ) ∧
    ((∃ f : ℝ → ℝ, Function.Periodic f period ∧ AnalyticOnNhd ℝ f univ ∧
      f ≠ 0 ∧ Cancels θ f) ↔ Balanced θ) ∧
    (Balanced θ → (∀ x, θ (-x) = -θ x) →
      Function.Periodic (witness θ) period ∧ ContDiff ℝ ∞ (witness θ) ∧
      (AnalyticOnNhd ℝ θ univ → AnalyticOnNhd ℝ (witness θ) univ) ∧
      (∃ x, witness θ x ≠ witness θ 0) ∧ Cancels θ (witness θ) ∧
      (∀ ψ : ℝ → ℂ, Continuous ψ →
        (∫ s in (0 : ℝ)..period, phase θ s * ψ (witness θ s)) = 0) ∧
      (∀ t : ℝ, Balanced (fun s => θ s + t * witness θ s))) := by sorry

end OMA.S_mo_349838
end
