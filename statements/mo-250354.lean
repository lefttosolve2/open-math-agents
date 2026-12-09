import Mathlib

namespace OMA.S_mo_250354

/-- Coordinate vector space `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Continuous linear endomorphisms of `ℝ^d` (smoothly representing `GL_d(ℝ)` coframes). -/
abbrev EndVec (d : ℕ) := Vec d →L[ℝ] Vec d

/-- Christoffel symbols of a flat connection defined by a smooth invertible parallel coframe `B`:
`Γ_B(y)(u, v) = B(y)⁻¹ ((D_u B)(y) v)`. -/
noncomputable def christoffel {d : ℕ} (B : Vec d → EndVec d) (y u v : Vec d) : Vec d :=
  Ring.inverse (B y) ((fderiv ℝ B y u) v)

/-- Symmetric (torsion-free) part of the Christoffel symbols:
`S_B(y)(u, v) = (1/2) (Γ_B(y)(u, v) + Γ_B(y)(v, u))`. -/
noncomputable def symChristoffel {d : ℕ} (B : Vec d → EndVec d) (y u v : Vec d) : Vec d :=
  (2 : ℝ)⁻¹ • (christoffel B y u v + christoffel B y v u)

/-- Torsion tensor of the connection: `T_B(y)(u, v) = Γ_B(y)(u, v) - Γ_B(y)(v, u)`. -/
noncomputable def torsion {d : ℕ} (B : Vec d → EndVec d) (y u v : Vec d) : Vec d :=
  christoffel B y u v - christoffel B y v u

/-- Covariant derivative `(∇_u T)(y)(v, w)` of the torsion tensor `T` with respect to `∇`. -/
noncomputable def covDerivTorsion {d : ℕ} (B : Vec d → EndVec d) (y u v w : Vec d) : Vec d :=
  fderiv ℝ (fun z => torsion B z v w) y u +
    christoffel B y u (torsion B y v w) -
    torsion B y (christoffel B y u v) w -
    torsion B y v (christoffel B y u w)

/-- Curvature tensor `R^S(y)(u, v, w)` of the symmetrized connection `∇^S = ∇ - (1/2) T`. -/
noncomputable def symCurvature {d : ℕ} (B : Vec d → EndVec d) (y u v w : Vec d) : Vec d :=
  fderiv ℝ (fun z => symChristoffel B z v w) y u -
    fderiv ℝ (fun z => symChristoffel B z u w) y v +
    symChristoffel B y u (symChristoffel B y v w) -
    symChristoffel B y v (symChristoffel B y u w)

/-- Covariant acceleration `∇_{γ'(t)} γ'(t)` of a curve `γ : ℝ → ℝ^d`. -/
noncomputable def covAccel {d : ℕ} (B : Vec d → EndVec d) (γ : ℝ → Vec d) (t : ℝ) : Vec d :=
  deriv (deriv γ) t + christoffel B (γ t) (deriv γ t) (deriv γ t)

/-- A smooth flat connection on a `d`-dimensional coordinate chart `U` around `p`, equipped with
its exponential map `expMap : Ω → U` on an open ball `Ω = Metric.ball 0 r ⊂ T_p M ≅ ℝ^d`. -/
structure FlatConnectionExp (d : ℕ) where
  U : Set (Vec d)
  hU_open : IsOpen U
  p : Vec d
  hp : p ∈ U
  r : ℝ
  hr : 0 < r
  B : Vec d → EndVec d
  hB_smooth : ContDiffOn ℝ (⊤ : ℕ∞) B U
  hB_unit : ∀ y ∈ U, IsUnit (B y)
  expMap : Vec d → Vec d
  invMap : Vec d → Vec d
  hexp_smooth : ContDiffOn ℝ (⊤ : ℕ∞) expMap (Metric.ball 0 r)
  hinv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) invMap U
  hexp_maps : Set.MapsTo expMap (Metric.ball 0 r) U
  hinv_maps : Set.MapsTo invMap U (Metric.ball 0 r)
  hinv_exp : ∀ x ∈ Metric.ball 0 r, invMap (expMap x) = x
  hexp_inv : ∀ y ∈ U, expMap (invMap y) = y
  hexp_zero : expMap 0 = p
  hexp_fderiv_zero : fderiv ℝ expMap 0 = ContinuousLinearMap.id ℝ (Vec d)
  hradial_geodesic : ∀ (v : Vec d) (t : ℝ), t • v ∈ Metric.ball 0 r →
    covAccel B (fun s => expMap (s • v)) t = 0

/-- `exp_p` maps every straight line `t ↦ v + t • w` in `Ω` into an unparametrized `∇`-geodesic,
i.e. `∇_{γ'} γ'(t) ∥ γ'(t)`. -/
def MapsStraightLinesToPregeodesics {d : ℕ} (F : FlatConnectionExp d) : Prop :=
  ∀ (v w : Vec d) (t : ℝ), v + t • w ∈ Metric.ball 0 F.r →
    ∃ c : ℝ, covAccel F.B (fun s => F.expMap (v + s • w)) t =
      c • deriv (fun s => F.expMap (v + s • w)) t

/-- `exp_p` maps every straight line `t ↦ v + t • w` in `Ω` into an affinely parametrized
`∇`-geodesic, i.e. `∇_{γ'} γ'(t) = 0`. -/
def MapsStraightLinesToAffineGeodesics {d : ℕ} (F : FlatConnectionExp d) : Prop :=
  ∀ (v w : Vec d) (t : ℝ), v + t • w ∈ Metric.ball 0 F.r →
    covAccel F.B (fun s => F.expMap (v + s • w)) t = 0

/-- Necessary and sufficient first-order PDE on the torsion `T` in arbitrary dimension `d`:
`(∇_u T)(v, w) + (1/2) T(T(u, v), w) + (1/2) T(v, T(u, w)) = 0`. -/
def TorsionCondition {d : ℕ} (F : FlatConnectionExp d) : Prop :=
  ∀ y ∈ F.U, ∀ u v w : Vec d,
    covDerivTorsion F.B y u v w +
      (2 : ℝ)⁻¹ • torsion F.B y (torsion F.B y u v) w +
      (2 : ℝ)⁻¹ • torsion F.B y v (torsion F.B y u w) = 0

/-- Flatness of the symmetrized connection `∇^S = ∇ - (1/2) T` on `U`. -/
def SymCurvatureZero {d : ℕ} (F : FlatConnectionExp d) : Prop :=
  ∀ y ∈ F.U, ∀ u v w : Vec d, symCurvature F.B y u v w = 0

/-- Simplified equivalent torsion PDE in dimension `d = 2`:
`(∇_u T)(v, w) = -(1/2) T(u, T(v, w))`. -/
def TorsionConditionDim2 (F : FlatConnectionExp 2) : Prop :=
  ∀ y ∈ F.U, ∀ u v w : Vec 2,
    covDerivTorsion F.B y u v w =
      -((2 : ℝ)⁻¹ • torsion F.B y u (torsion F.B y v w))


/-- Complete characterization of smooth flat connections whose exponential map sends straight
lines to geodesics (MathOverflow 250354):
1. In every dimension `d`, `exp_p` maps straight lines to unparametrized geodesics iff
   `(∇_u T)(v, w) + (1/2) T(T(u, v), w) + (1/2) T(v, T(u, w)) = 0`, iff `exp_p` maps straight
   lines to affinely parametrized geodesics, iff the symmetrized connection `∇^S` is flat.
2. In the particular case `d = 2`, this simplifies to `(∇_u T)(v, w) = -(1/2) T(u, T(v, w))`.
3. For every `d ≥ 2`, smooth flat non-symmetric (`T ≠ 0`) connections with this property exist.
-/
theorem main :
    (∀ (d : ℕ) (F : FlatConnectionExp d),
      (MapsStraightLinesToPregeodesics F ↔ TorsionCondition F) ∧
      (MapsStraightLinesToPregeodesics F ↔ MapsStraightLinesToAffineGeodesics F) ∧
      (TorsionCondition F ↔ SymCurvatureZero F)) ∧
    (∀ (F : FlatConnectionExp 2),
      MapsStraightLinesToPregeodesics F ↔ TorsionConditionDim2 F) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∃ F : FlatConnectionExp d,
        MapsStraightLinesToPregeodesics F ∧
        ∃ u v : Vec d, torsion F.B F.p u v ≠ 0) := by
  sorry

end OMA.S_mo_250354
