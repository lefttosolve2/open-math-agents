import Mathlib

/-!
# Can an ellipse roll down a tilted sine curve without jumping?

Source: https://mathoverflow.net/questions/468544

A uniform solid ellipse of width `1` (semi-minor axis `1 / 2`) and height `√2` (semi-major axis
`1 / √2`), whose focus rolls along a horizontal line when the ellipse rolls without slipping along
the horizontal sine curve `y = (1 / 2) * sin (2 * x)`, is placed on the same sine curve tilted
downward (clockwise) by an angle `θ ∈ (0, π / 2]` under uniform downward gravity `(0, -g)`. The
question asks for which tilt angles `θ` (if any) the ellipse rolls down the tilted sine curve
without losing contact (jumping).

We formalize the full planar `C^2` Newton-Euler rigid-body dynamics of the uniform solid ellipse
(for arbitrary mass `m > 0` and gravitational acceleration `g > 0`, with polar moment of inertia
defined as the Lebesgue integral over the solid ellipse) rolling without slipping along the upper
side of the `θ`-tilted curve `y = (1 / 2) * sin (2 * x)` under unilateral contact
(`0 ≤ normalForce t` for all `t ≥ 0`) and advancing down the curve (`contactX t → +∞` as
`t → +∞`). No upper bound on tangential static friction is imposed.
-/

namespace OMA.S_mo_468544

/-- Counterclockwise rotation of a planar point `p` by angle `φ`. -/
noncomputable def rot (φ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos φ * p.1 - Real.sin φ * p.2, Real.sin φ * p.1 + Real.cos φ * p.2)

/-- Counterclockwise quarter-turn `(x, y) ↦ (-y, x)`. -/
def perp (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1)

/-- Signed two-dimensional scalar cross product (torque) `p.1 * q.2 - p.2 * q.1`. -/
def cross (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - p.2 * q.1

/-- Semi-minor axis `1 / 2` of the ellipse (total width `1`). -/
noncomputable def semiMinor : ℝ :=
  1 / 2

/-- Semi-major axis `1 / √2` of the ellipse (total height `√2`). -/
noncomputable def semiMajor : ℝ :=
  1 / Real.sqrt 2

/-- Reference solid ellipse of width `1` and height `√2`, centered at its center of mass. -/
def solidEllipse : Set (ℝ × ℝ) :=
  {q | (q.1 / semiMinor) ^ 2 + (q.2 / semiMajor) ^ 2 ≤ 1}

/-- Boundary of the reference solid ellipse of width `1` and height `√2`. -/
def ellipseBoundary : Set (ℝ × ℝ) :=
  {q | (q.1 / semiMinor) ^ 2 + (q.2 / semiMajor) ^ 2 = 1}

/-- World-frame solid ellipse with center of mass `c` and orientation angle `φ`. -/
def placedEllipse (c : ℝ × ℝ) (φ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ q ∈ solidEllipse, p = c + rot φ q}

/-- Polar moment of inertia about the center of mass of the uniform solid ellipse of mass `m`. -/
noncomputable def momentOfInertia (m : ℝ) : ℝ :=
  (m / MeasureTheory.volume.real solidEllipse) *
    ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2)

/-- The untilted sine curve `x ↦ (x, (1 / 2) * sin (2 * x))`. -/
noncomputable def sineCurve (x : ℝ) : ℝ × ℝ :=
  (x, (1 / 2) * Real.sin (2 * x))

/-- The sine curve `y = (1 / 2) * sin (2 * x)` tilted clockwise by angle `θ`. -/
noncomputable def tiltedSineCurve (θ x : ℝ) : ℝ × ℝ :=
  rot (-θ) (sineCurve x)

/-- Closed region on and above the `θ`-tilted sine curve `y = (1 / 2) * sin (2 * x)`. -/
def tiltedUpperRegion (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x y : ℝ, (1 / 2) * Real.sin (2 * x) ≤ y ∧ p = rot (-θ) (x, y)}

/-- Arc-length speed `√(1 + cos²(2x))` of `sineCurve` at parameter `x`. -/
noncomputable def arcSpeed (x : ℝ) : ℝ :=
  Real.sqrt (1 + (Real.cos (2 * x)) ^ 2)

/-- Forward unit tangent vector to the `θ`-tilted sine curve at parameter `x`. -/
noncomputable def tiltedUnitTangent (θ x : ℝ) : ℝ × ℝ :=
  rot (-θ) (1 / arcSpeed x, Real.cos (2 * x) / arcSpeed x)

/-- Outward (upward) unit normal vector to the `θ`-tilted sine curve at parameter `x`. -/
noncomputable def tiltedUnitNormal (θ x : ℝ) : ℝ × ℝ :=
  rot (-θ) (-Real.cos (2 * x) / arcSpeed x, 1 / arcSpeed x)

/-- A planar `C^2` rigid-body rolling-without-slipping motion on `[0, ∞)` of the uniform solid
ellipse of mass `m` along the upper side of the `θ`-tilted sine curve under downward vertical
gravity `(0, -g)`. -/
structure RollingMotion (m g θ : ℝ) where
  center : ℝ → ℝ × ℝ
  angle : ℝ → ℝ
  contactX : ℝ → ℝ
  normalForce : ℝ → ℝ
  tangentialForce : ℝ → ℝ
  center_contDiff : ContDiff ℝ 2 center
  angle_contDiff : ContDiff ℝ 2 angle
  contactX_contDiff : ContDiff ℝ 1 contactX
  contact_mem : ∀ t : ℝ, 0 ≤ t →
    rot (-(angle t)) (tiltedSineCurve θ (contactX t) - center t) ∈ ellipseBoundary
  above_curve : ∀ t : ℝ, 0 ≤ t →
    placedEllipse (center t) (angle t) ⊆ tiltedUpperRegion θ
  no_slip : ∀ t : ℝ, 0 ≤ t →
    deriv center t + deriv angle t • perp (tiltedSineCurve θ (contactX t) - center t) = 0
  linear_momentum : ∀ t : ℝ, 0 ≤ t →
    m • deriv (deriv center) t =
      (0, -(m * g)) +
        normalForce t • tiltedUnitNormal θ (contactX t) +
        tangentialForce t • tiltedUnitTangent θ (contactX t)
  angular_momentum : ∀ t : ℝ, 0 ≤ t →
    momentOfInertia m * deriv (deriv angle) t =
      cross (tiltedSineCurve θ (contactX t) - center t)
        (normalForce t • tiltedUnitNormal θ (contactX t) +
          tangentialForce t • tiltedUnitTangent θ (contactX t))

/-- The motion rolls down the tilted sine curve without losing contact (jumping): the normal
reaction force stays nonnegative for all `t ≥ 0` and `contactX t → +∞` as `t → +∞`. -/
def RollsDownWithoutJumping {m g θ : ℝ} (M : RollingMotion m g θ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ M.normalForce t) ∧
    Filter.Tendsto M.contactX Filter.atTop Filter.atTop

/-- Existence of a tilt angle `θ ∈ (0, π / 2]` for which the uniform solid ellipse of width `1`
and height `√2` rolls down the `θ`-tilted curve `y = (1 / 2) * sin (2 * x)` without jumping. -/
theorem main :
    ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      ∃ m : ℝ, 0 < m ∧ ∃ g : ℝ, 0 < g ∧
        ∃ M : RollingMotion m g θ, RollsDownWithoutJumping M := by
  sorry

end OMA.S_mo_468544
