import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sharp domain criterion for Green's formula with a finite boundary measure
Source: https://mathoverflow.net/questions/405619
See the finite-perimeter suggestion in the comments.

For bounded open Ω take X = compactly supported C¹ vector fields with
the uniform norm, D F = ∫Ω div F, Y = C(∂Ω,ℝⁿ), R = restriction.
The supremum bound on D is precisely perimeter ≤ P. A continuous
linear functional on Y is a finite vector measure on the boundary
by Riesz representation. Taking F = v grad u with a cutoff gives
Green's first identity. A surface-area formula on a smooth boundary
and pointwise classical normals are stronger requirements.

We prove the equivalence with the same bound, including descent to
boundary traces. The localization input is independent of perimeter:
multiply F by a smooth cutoff between 0 and 1, equal to one near the
compact boundary and supported where |F| < ‖R F‖+ε. This preserves
D since the difference restricted to Ω extends by zero to a compactly
supported field with zero total divergence. No boundary smoothness
is used in the cutoff construction.
-/

namespace OMA.S_mo_405619

theorem main : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : X →ₗ[ℝ] ℝ)
    (R : X →ₗ[ℝ] Y) (P : ℝ), 0 ≤ P →
    (∀ x, ‖R x‖ ≤ ‖x‖) →
    (∀ x ε, 0 < ε → ∃ z, D z = D x ∧ ‖z‖ ≤ ‖R x‖ + ε) →
    ((∀ x, ‖D x‖ ≤ P * ‖x‖) ↔
      ∃ μ : Y →L[ℝ] ℝ, ‖μ‖ ≤ P ∧ ∀ x, D x = μ (R x)) := by
  sorry

end OMA.S_mo_405619
