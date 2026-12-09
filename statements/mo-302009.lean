import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# (Some possible obstructions to) Limit cycles as closed geodesics (3)

Source: https://mathoverflow.net/questions/302009

Let `M` be a Riemannian surface equipped with a geodesic foliation `ℱ`. One says that `ℱ` has the
*local isocline property* if for every `p ∈ M` there exists a geodesic `α` passing through `p` that
is locally transverse to `ℱ` and meets the leaves of `ℱ` at a fixed Riemannian angle.

Given a quadratic polynomial vector field `X = P ∂_x + Q ∂_y` on `ℝ²`, define the algebraic curve
`C = {(x, y) ∈ ℝ² | y P(x, y) - x Q(x, y) = 0}` and `M = ℝ² \ C`. For a smooth nowhere-vanishing
radial vector field `W` on `M` (proportional to `x ∂_x + y ∂_y`), equip `M` with the Riemannian
metric for which `{(x² + y²) / (y P - x Q) · X, W}` is an orthonormal frame, making the orbits of
`X` in `M` into a geodesic foliation `ℱ`.

Question: Does every quadratic polynomial vector field on `ℝ²` (with `M` nonempty) yield a geodesic
foliation satisfying the local isocline property (for some choice of smooth radial frame field `W`,
and in particular for every such `W`)?
-/

open scoped ContDiff

namespace OMA.S_mo_302009

/-- A pair of polynomials `P, Q ∈ ℝ[x, y]` defines a quadratic polynomial vector field
`X = P ∂_x + Q ∂_y` on `ℝ²` if `max (deg P) (deg Q) = 2`. -/
def IsQuadraticVectorField (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  max P.totalDegree Q.totalDegree = 2

/-- Evaluation of the planar polynomial vector field `X = P ∂_x + Q ∂_y` at `p = (x, y) ∈ ℝ²`. -/
noncomputable def polyVecField (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![p.1, p.2] P, MvPolynomial.eval ![p.1, p.2] Q)

/-- The algebraic curve `C = {(x, y) ∈ ℝ² | y P(x, y) - x Q(x, y) = 0}`. -/
def tangencyCurve (P Q : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 * (polyVecField P Q p).1 - p.1 * (polyVecField P Q p).2 = 0}

/-- The open surface `M = ℝ² \ C` on which `X` is transverse to the radial direction. -/
def surfaceDomain (P Q : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  (tangencyCurve P Q)ᶜ

/-- The first orthonormal frame vector field `((x² + y²) / (y P(x, y) - x Q(x, y))) · X(x, y)`. -/
noncomputable def flowFrameField (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 ^ 2 + p.2 ^ 2) / (p.2 * (polyVecField P Q p).1 - p.1 * (polyVecField P Q p).2)) •
    polyVecField P Q p

/-- A smooth nowhere-vanishing vector field `W` on `M` proportional to `x ∂_x + y ∂_y`. -/
def IsSmoothRadialField (M : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ W M ∧ (∀ p ∈ M, W p ≠ 0) ∧ ∀ p ∈ M, ∃ c : ℝ, W p = c • p

/-- The Riemannian inner product `g_p(u, v)` on `T_p M = ℝ × ℝ` uniquely determined by declaring
`{E₁(p), E₂(p)}` to be an orthonormal basis at `p`. -/
noncomputable def frameMetric (E₁ E₂ : ℝ × ℝ → ℝ × ℝ) (p u v : ℝ × ℝ) : ℝ :=
  let det := (E₁ p).1 * (E₂ p).2 - (E₁ p).2 * (E₂ p).1
  let u₁ := (u.1 * (E₂ p).2 - u.2 * (E₂ p).1) / det
  let u₂ := ((E₁ p).1 * u.2 - (E₁ p).2 * u.1) / det
  let v₁ := (v.1 * (E₂ p).2 - v.2 * (E₂ p).1) / det
  let v₂ := ((E₁ p).1 * v.2 - (E₁ p).2 * v.1) / det
  u₁ * v₁ + u₂ * v₂

/-- A smooth regular curve `α : I → M` on an open interval `I ⊆ ℝ` is a geodesic of `(M, g)`
(critical point of the Riemannian energy under all smooth proper variations on compact subintervals
`[a, b] ⊆ I`). -/
def IsGeodesicOn (M : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ)
    (α : ℝ → ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ ∞ α I ∧ (∀ s ∈ I, α s ∈ M) ∧ (∀ s ∈ I, deriv α s ≠ 0) ∧
    ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I →
      ∀ η : ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ η I → η a = 0 → η b = 0 →
        HasDerivAt
          (fun r : ℝ => ∫ s in a..b,
            g (α s + r • η s) (deriv α s + r • deriv η s) (deriv α s + r • deriv η s))
          0 0

/-- A curve `α` is an isocline geodesic through `p ∈ M` for the geodesic foliation of `X` on
`(M, g)` if it is a geodesic defined on an open neighborhood of `s₀` with `α(s₀) = p` that is
everywhere transverse to the orbits of `X` and meets them at a constant Riemannian angle `θ`. -/
def IsIsoclineThrough (P Q : MvPolynomial (Fin 2) ℝ) (W : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) (α : ℝ → ℝ × ℝ) : Prop :=
  let M := surfaceDomain P Q
  let g := frameMetric (flowFrameField P Q) W
  ∃ (s₀ ε θ : ℝ),
    0 < ε ∧ α s₀ = p ∧ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∧
    IsGeodesicOn M g α (Set.Ioo (s₀ - ε) (s₀ + ε)) ∧
    (∀ s ∈ Set.Ioo (s₀ - ε) (s₀ + ε), ¬ ∃ c : ℝ, deriv α s = c • polyVecField P Q (α s)) ∧
    ∀ s ∈ Set.Ioo (s₀ - ε) (s₀ + ε),
      |g (α s) (deriv α s) (polyVecField P Q (α s))| =
        Real.sqrt (g (α s) (deriv α s) (deriv α s)) *
          Real.sqrt (g (α s) (polyVecField P Q (α s)) (polyVecField P Q (α s))) * Real.cos θ

/-- The geodesic foliation on `M = ℝ² \ C` associated to `(P, Q, W)` satisfies the local isocline
property if every point `p ∈ M` admits an isocline geodesic passing through `p`. -/
def HasLocalIsoclineProperty (P Q : MvPolynomial (Fin 2) ℝ) (W : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p ∈ surfaceDomain P Q, ∃ α : ℝ → ℝ × ℝ, IsIsoclineThrough P Q W p α

/-- Every quadratic polynomial vector field `X = P ∂_x + Q ∂_y` on `ℝ²` with `M = ℝ² \ C` nonempty
admits a smooth nowhere-vanishing radial frame field `W` on `M` whose associated geodesic foliation
satisfies the local isocline property. -/
theorem main :
    ∀ P Q : MvPolynomial (Fin 2) ℝ,
      IsQuadraticVectorField P Q →
      (surfaceDomain P Q).Nonempty →
      ∃ W : ℝ × ℝ → ℝ × ℝ,
        IsSmoothRadialField (surfaceDomain P Q) W ∧ HasLocalIsoclineProperty P Q W := by
  sorry

end OMA.S_mo_302009
