import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hölder isoperimetric problem

Source: https://mathoverflow.net/questions/310957

For a circle `S_r` of radius `r > 0` in `ℝ²` equipped with its geodesic path metric
`d(x, y) = r * θ` (where `θ ∈ [0, π]` is the angle between `x` and `y`) and a Hölder exponent
`α ∈ (1/2, 1)`, consider all mappings `f : S_r → ℝ²` satisfying `‖f x - f y‖ ≤ d(x, y) ^ α` for
all `x, y ∈ S_r`, with enclosed area given by the integral over `ℝ²` of the winding number of `f`.
The problem asks whether this enclosed area is maximized by a circle (of some radius depending on
`r` and `α`).
-/

namespace OMA.S_mo_310957

/-- Two-dimensional Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.val = 0 then x else y)

/-- The circle `S_r` of radius `r` centered at the origin in `ℝ²`. -/
def circleOfRadius (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = r}

/-- The geodesic path metric `d(x, y) = r * θ` on `S_r`, where `θ` is the angle between the
vectors `x` and `y`. -/
noncomputable def circlePathDist (r : ℝ) (x y : circleOfRadius r) : ℝ :=
  r * InnerProductGeometry.angle x.1 y.1

/-- Admissibility condition `‖f x - f y‖ ≤ d(x, y) ^ α` for all `x, y ∈ S_r` (with no further
assumptions on `f`). -/
def IsHolderCurve (r α : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x y : circleOfRadius r, ‖f x - f y‖ ≤ circlePathDist r x y ^ α

/-- Continuous counterclockwise angular lift `φ : [0, 2π] → ℝ` of `t ↦ f(r cos t, r sin t) - z`. -/
def IsAngularLift (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ x : circleOfRadius r,
      x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
      f x - z = ‖f x - z‖ • planeVec (Real.cos (φ t)) (Real.sin (φ t))

/-- Predicate asserting that `f` has topological winding number `k ∈ ℤ` around `z ∈ ℝ² \ f(S_r)`. -/
def HasWindingNumber (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (k : ℤ) : Prop :=
  z ∉ Set.range f ∧
    ∃ φ : ℝ → ℝ, IsAngularLift r f z φ ∧
      φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (k : ℝ)

/-- The topological winding number of `f` around `z ∈ ℝ²`, equal to `0` on `f(S_r)`. -/
noncomputable def windingNumber (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  @dite ℤ (∃ k : ℤ, HasWindingNumber r f z k) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

/-- The enclosed area of `f(S_r)`, defined as the Lebesgue integral over `ℝ²` of the winding
number relative to `f(S_r)`. -/
noncomputable def enclosedArea (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), (windingNumber r f z : ℝ)

/-- Predicate asserting that the image `f(S_r)` is a Euclidean circle in `ℝ²`. -/
def MapsOntoCircle (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
    0 < R ∧ Set.range f = {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}

theorem main :
    ∀ (r α : ℝ), 0 < r → 1 / 2 < α → α < 1 →
      ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderCurve r α f ∧ MapsOntoCircle r f ∧
          ∀ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
            IsHolderCurve r α g → enclosedArea r g ≤ enclosedArea r f := by
  sorry

end OMA.S_mo_310957
