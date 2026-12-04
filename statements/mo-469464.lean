import Mathlib

/-!
# Does the complex interpolation space (L¹(ℝ), W²,¹(ℝ))₁/₂ continuously embed into L∞(ℝ)?

Source: https://mathoverflow.net/questions/469464
Credit: @bufoproover

For 1 < p < ∞, complex interpolation of Lᵖ(ℝ) and W²,ᵖ(ℝ) at θ = 1/2
gives W¹,ᵖ(ℝ). At p = 1, the post notes an inclusion into the Besov
space B¹₁,∞(ℝ) and asks whether the interpolation space continuously
embeds into L∞(ℝ), as W¹,¹(ℝ) does. As an alternative to answering the
title question, the post asks how to decide whether log |log |x|| belongs
to the corresponding interpolation space on B = [−1, 1]. It suggests
this function, with a suitable cutoff at infinity on the whole line,
as a possible counterexample. The theorem states the affirmative answer
to the title question.

All Lebesgue spaces on ℝ use Lebesgue measure and complex-valued functions
modulo equality almost everywhere. The Sobolev endpoint is the subspace
of L¹ whose first and second weak derivatives are in L¹, with norm the
sum of the three L¹ norms. Weak derivatives are tested by integration
by parts against smooth compactly supported functions on ℝ, without
complex conjugation.

For Calderón complex interpolation, the sum space is L¹. A strip family
is bounded and continuous in L¹ on 0 ≤ Re z ≤ 1 and holomorphic on
0 < Re z < 1. Its traces at it and 1 + it, for all real t, are continuous
and tend to zero at both ends of their boundary lines in L¹ and W²,¹,
respectively. An interpolation element is the value at z = 1/2 of such a
family. Its norm is the infimum of the common upper bounds on the two
boundary norms over all families giving that value. Continuous embedding
means that one finite constant bounds the essential supremum norm by
the interpolation norm for every such element, with the inclusion
preserving the function almost everywhere.
-/

namespace OMA.S_mo_469464

open MeasureTheory Complex.HadamardThreeLines
open scoped Topology

def IsWeakDerivative (u v : Lp ℂ 1 (volume : Measure ℝ)) : Prop :=
  ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℂ ⊤,
    (∫ x : ℝ, u x * deriv φ.toFun x ∂volume) =
      -(∫ x : ℝ, v x * φ.toFun x ∂volume)

def ContinuousVanishing (u : ℝ → Lp ℂ 1 (volume : Measure ℝ)) : Prop :=
  Continuous u ∧ Filter.Tendsto u (Filter.cocompact ℝ) (𝓝 0)

def HasStripBoundAtHalf (f : Lp ℂ 1 (volume : Measure ℝ)) (r : ℝ) : Prop :=
  ∃ (F : ℂ → Lp ℂ 1 (volume : Measure ℝ))
    (D₁ D₂ : ℝ → Lp ℂ 1 (volume : Measure ℝ)),
    let F₀ := fun t : ℝ => F (Complex.ofReal t * Complex.I)
    let F₁ := fun t : ℝ => F (1 + Complex.ofReal t * Complex.I)
    ContinuousOn F (verticalClosedStrip 0 1) ∧
    DifferentiableOn ℂ F (verticalStrip 0 1) ∧
    (∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M) ∧
    F (1 / 2 : ℂ) = f ∧
    ContinuousVanishing F₀ ∧ ContinuousVanishing F₁ ∧
    ContinuousVanishing D₁ ∧ ContinuousVanishing D₂ ∧
    (∀ t : ℝ,
      IsWeakDerivative (F₁ t) (D₁ t) ∧
      IsWeakDerivative (D₁ t) (D₂ t) ∧
      ‖F₀ t‖ ≤ r ∧
      ‖F₁ t‖ + ‖D₁ t‖ + ‖D₂ t‖ ≤ r)

noncomputable def halfInterpolationNorm (f : Lp ℂ 1 (volume : Measure ℝ)) : ℝ :=
  sInf {r : ℝ | HasStripBoundAtHalf f r}

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Lp ℂ 1 (volume : Measure ℝ), (∃ r : ℝ, HasStripBoundAtHalf f r) →
        ∃ g : Lp ℂ ⊤ (volume : Measure ℝ),
          (∀ᵐ x ∂(volume : Measure ℝ), f x = g x) ∧
          ‖g‖ ≤ C * halfInterpolationNorm f := by
  sorry

end OMA.S_mo_469464
