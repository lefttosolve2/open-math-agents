import Mathlib

/-!
# Location of the endpoints of two parametric curves

Source: https://mathoverflow.net/questions/289250
Credit: @SirMacke

Two plane curves `C₁`, `C₂` are parametrized by the angle `θ` of the outward normal with the
x-axis, with `r = 0.2`, `μ > 1`, and
  `dx/dθ = - sin θ / κ(θ)`, `dy/dθ = cos θ / κ(θ)`,
where for `C₁`
  `κ = max { ((1-x) cos θ + (1-y) sin θ) / (r / cos² θ + r / (μ² sin² θ)),
             (-(1+x) cos θ + (2-y) sin θ) / (r / (μ² sin² θ)) }`
and for `C₂`
  `κ = max { ((1-x) cos θ + (1-y) sin θ) / (r / (μ² cos² θ) + r / sin² θ),
             (-(1+x) cos θ + (2-y) sin θ) / (r / sin² θ) }`.
Both curves start from a point `(w, w)` with `w ∈ [0.5, 1]`, `C₁` at the angle `π/4 + Δ` and
`C₂` at the angle `π/4 - Δ`, for some `Δ ∈ [0, π/12]`; `θ` runs over `[θ₀^{Cᵢ}, π/2]`. The initial
point is chosen so that the curvature stays strictly positive. Claim:
  `x^{C₁}(π/2) = x^{C₂}(π/2) → y^{C₁}(π/2) > y^{C₂}(π/2)`.

Formalization notes:
* Reading: both curves start at the same point `(w, w)` and share the same `Δ` (the source says
  "Both the curves start from some point `(w,w)`" and introduces one `Δ` for both angles).
* The ODE is required on `[θ₀, π/2)` (one-sided derivatives, the right derivative at `θ₀`) with
  `κ > 0` there, and the curve is continuous on `[θ₀, π/2]`, so `(x(π/2), y(π/2))` is the limit
  endpoint. At `θ = π/2` the formulas contain `r / cos² θ = r / 0`, which is why the ODE is not
  imposed at that single point (in Lean `r / 0 = 0` would change the formula there).
* Every solution of the initial value problem is quantified over; the right-hand side is locally
  Lipschitz where `κ > 0`, so this is the solution of the source.
* The source's alternative claim (`y^{C₁}(π/2) = y^{C₂}(π/2) → x^{C₁}(π/2) > x^{C₂}(π/2)`) is not
  part of this statement.
* Numerically (RK4) the hypothesis `x^{C₁}(π/2) = x^{C₂}(π/2)` is attained, e.g. for `Δ = 0`,
  `μ = 3`, `w ≈ 0.8416`, with `y^{C₁}(π/2) - y^{C₂}(π/2) ≈ 0.097 > 0`.
-/

namespace OMA.S_mo_289250

open Real Set

/-- The curvature of `C₁` at the point `(x, y)` and normal angle `θ`. -/
noncomputable def kappa₁ (μ r x y θ : ℝ) : ℝ :=
  max (((1 - x) * cos θ + (1 - y) * sin θ) / (r / cos θ ^ 2 + r / (μ ^ 2 * sin θ ^ 2)))
    ((-(1 + x) * cos θ + (2 - y) * sin θ) / (r / (μ ^ 2 * sin θ ^ 2)))

/-- The curvature of `C₂` at the point `(x, y)` and normal angle `θ`. -/
noncomputable def kappa₂ (μ r x y θ : ℝ) : ℝ :=
  max (((1 - x) * cos θ + (1 - y) * sin θ) / (r / (μ ^ 2 * cos θ ^ 2) + r / sin θ ^ 2))
    ((-(1 + x) * cos θ + (2 - y) * sin θ) / (r / sin θ ^ 2))

/-- `θ ↦ (x θ, y θ)` on `[θ₀, π/2]` solves `dx/dθ = - sin θ / κ`, `dy/dθ = cos θ / κ` with
`(x θ₀, y θ₀) = (w, w)`, and the curvature `κ` stays strictly positive. -/
def IsCurve (κ : ℝ → ℝ → ℝ → ℝ) (θ₀ w : ℝ) (x y : ℝ → ℝ) : Prop :=
  x θ₀ = w ∧ y θ₀ = w ∧
  ContinuousOn x (Icc θ₀ (π / 2)) ∧ ContinuousOn y (Icc θ₀ (π / 2)) ∧
  ∀ θ ∈ Ico θ₀ (π / 2), 0 < κ (x θ) (y θ) θ ∧
    HasDerivWithinAt x (-sin θ / κ (x θ) (y θ) θ) (Ici θ) θ ∧
    HasDerivWithinAt y (cos θ / κ (x θ) (y θ) θ) (Ici θ) θ

theorem main : ∀ μ : ℝ, 1 < μ → ∀ w ∈ Icc (1 / 2 : ℝ) 1, ∀ Δ ∈ Icc (0 : ℝ) (π / 12),
    ∀ x₁ y₁ x₂ y₂ : ℝ → ℝ,
      IsCurve (kappa₁ μ (1 / 5)) (π / 4 + Δ) w x₁ y₁ →
      IsCurve (kappa₂ μ (1 / 5)) (π / 4 - Δ) w x₂ y₂ →
      x₁ (π / 2) = x₂ (π / 2) → y₂ (π / 2) < y₁ (π / 2) := by
  sorry

end OMA.S_mo_289250
