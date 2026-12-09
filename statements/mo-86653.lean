import Mathlib

/-!
# Local minimum from directional derivatives in the space of convex bodies

Let `μ` be a Borel probability measure on the unit sphere `S² ⊆ ℝ³` (`μ(S²) = 1`) with vanishing
first moment `∫_{S²} u dμ(u) = 0` whose projection onto the space of spherical harmonics of degree
`n` is nonzero for every `n > 1`. For a three-dimensional convex body `K ⊆ ℝ³` with volume `V(K)`
and support height function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩`, define the directional `μ`-width
`f_ϑ(K) = ∫_{S²} h_K(ϑ(u)) dμ(u)` for `ϑ ∈ SO(3)`, the minimum generalized width
`f_2(K) = inf_{ϑ ∈ SO(3)} f_ϑ(K)`, the cube-root volume `f_1(K) = V(K)^{1/3}`, and the homothety-
invariant ratio `f(K) = f_1(K) / f_2(K)`. (Under these hypotheses on `μ`, for every convex body `K`
not homothetic to the unit ball `B`, `g(α) = f((1 - α) B + α K)` has strictly positive right
derivative at `α = 0`, while `g` is constant when `K` is homothetic to `B`.)

This file asks whether the unit ball `B` is necessarily a local minimum of `f` with respect to the
Hausdorff metric `d`: does there exist `ε > 0` such that `f(K) ≥ f(B)` for every three-dimensional
convex body `K ⊆ ℝ³` with `d(K, B) < ε`?

*Reference:* <https://mathoverflow.net/questions/86653>
-/

namespace OMA.S_mo_86653

open MeasureTheory

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed Euclidean unit ball `B ⊆ ℝ³`. -/
def unitBall : Set R3 := Metric.closedBall 0 1

/-- The Euclidean unit sphere `S² ⊆ ℝ³`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : R3) 1

/-- A three-dimensional convex body in `ℝ³`: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Predicate defining the special orthogonal group `SO(3)` of `3 × 3` real orthogonal matrices
of determinant `1`. -/
def IsSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R * R.transpose = 1 ∧ R.det = 1

/-- The rotation group `SO(3)`. -/
abbrev SO3 : Type := {R : Matrix (Fin 3) (Fin 3) ℝ // IsSO3 R}

/-- Action of a rotation `ϑ ∈ SO(3)` on `ℝ³`. -/
def applyRot (R : SO3) (x : R3) : R3 :=
  WithLp.toLp 2 (Matrix.mulVec R.1 x.ofLp)

/-- The support height function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩` of a body `K ⊆ ℝ³`. -/
noncomputable def supportHeight (K : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => @inner ℝ R3 _ x u) '' K)

/-- The directional `μ`-width `f_ϑ(K) = ∫_{S²} h_K(ϑ(u)) dμ(u)` for `ϑ ∈ SO(3)`. -/
noncomputable def dirWidth (μ : Measure UnitSphere) (R : SO3) (K : Set R3) : ℝ :=
  ∫ u : UnitSphere, supportHeight K (applyRot R u.1) ∂μ

/-- The minimum generalized width `f_2(K) = min_{ϑ ∈ SO(3)} f_ϑ(K)`. -/
noncomputable def minGenWidth (μ : Measure UnitSphere) (K : Set R3) : ℝ :=
  ⨅ R : SO3, dirWidth μ R K

/-- The cube root of the volume `f_1(K) = V(K)^{1/3}`. -/
noncomputable def volCubeRoot (K : Set R3) : ℝ :=
  (volume K).toReal ^ ((1 : ℝ) / 3)

/-- The ratio functional `f(K) = f_1(K) / f_2(K) = V(K)^{1/3} / min_{ϑ ∈ SO(3)} f_ϑ(K)`. -/
noncomputable def generalizedWidthRatio (μ : Measure UnitSphere) (K : Set R3) : ℝ :=
  volCubeRoot K / minGenWidth μ K

/-- Vanishing first moment condition `∫_{S²} u dμ(u) = 0`. -/
def HasZeroFirstMoment (μ : Measure UnitSphere) : Prop :=
  ∀ i : Fin 3, ∫ u : UnitSphere, u.1.ofLp i ∂μ = 0

/-- The formal Euclidean Laplacian `Δ P = ∑_{i=1}^3 ∂²P / ∂x_i²` on `ℝ[x_1, x_2, x_3]`. -/
noncomputable def polyLaplacian (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

/-- A real homogeneous harmonic polynomial of degree `n` on `ℝ³`, whose restriction to `S²` is a
spherical harmonic of degree `n`. -/
def IsHarmonicHomogPoly (n : ℕ) (P : MvPolynomial (Fin 3) ℝ) : Prop :=
  P.IsHomogeneous n ∧ polyLaplacian P = 0

/-- Restriction of a polynomial `P ∈ ℝ[x_1, x_2, x_3]` to `S²`. -/
noncomputable def evalSphere (P : MvPolynomial (Fin 3) ℝ) (u : UnitSphere) : ℝ :=
  MvPolynomial.eval u.1.ofLp P

/-- Nonvanishing of the projection of `μ` onto the space of spherical harmonics of degree `n`. -/
def HasNonzeroHarmonicProjection (μ : Measure UnitSphere) (n : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℝ, IsHarmonicHomogPoly n P ∧
    ∫ u : UnitSphere, evalSphere P u ∂μ ≠ 0

/-- For every Borel probability measure `μ` on `S²` with `∫_{S²} u dμ(u) = 0` whose projection
onto the space of spherical harmonics of degree `n` is nonzero for every `n > 1`, is the unit
ball `B` necessarily a local minimum in the Hausdorff metric of
`f(K) = V(K)^{1/3} / min_{ϑ ∈ SO(3)} ∫_{S²} h_K(ϑ(u)) dμ(u)` on the space of three-dimensional
convex bodies? -/
theorem main :
    ∀ (μ : Measure UnitSphere),
      IsProbabilityMeasure μ →
      HasZeroFirstMoment μ →
      (∀ n : ℕ, 1 < n → HasNonzeroHarmonicProjection μ n) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ K : Set R3, IsConvexBody K →
          Metric.hausdorffDist K unitBall < ε →
          generalizedWidthRatio μ unitBall ≤ generalizedWidthRatio μ K := by
  sorry

end OMA.S_mo_86653
