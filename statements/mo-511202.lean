import Mathlib

/-!
# Local analytic first integrals of a quadratic planar vector field

Source [MathOverflow 511202](https://mathoverflow.net/questions/511202).
-/

namespace OMA.S_mo_511202

/-- The vector field $\dot{x}=y^2$, $\dot{y}=a_{02}y^2+a_{01}y+a_{10}x$. -/
def vectorField (a02 a01 a10 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 ^ 2, a02 * p.2 ^ 2 + a01 * p.2 + a10 * p.1)

/-- A nonconstant real-analytic first integral on a ball about the equilibrium at the origin.
Its differential vanishes in the direction of the vector field throughout the ball. -/
def HasAnalyticFirstIntegral (a02 a01 a10 : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ × ℝ → ℝ,
    AnalyticOnNhd ℝ F (Metric.ball 0 r) ∧
    (∃ p ∈ Metric.ball 0 r, F p ≠ F 0) ∧
    ∀ p ∈ Metric.ball 0 r, fderiv ℝ F p (vectorField a02 a01 a10 p) = 0

/-- Is local analytic integrability equivalent to one of the two parameter conditions?
The local domain is taken around the origin, the equilibrium discussed in the question.
The second parameter condition uses $a_{01}\ne 0$, so that its quotient is defined. -/
theorem main :
    ∀ a02 a01 a10 : ℝ, a10 ≠ 0 →
      (HasAnalyticFirstIntegral a02 a01 a10 ↔
        (a02 = 0 ∧ a01 = 0) ∨ (a01 ≠ 0 ∧ a02 = -a10 / a01)) := by
  sorry

end OMA.S_mo_511202
