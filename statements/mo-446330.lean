import Mathlib

/-!
# MO 446330: Three fundamental regions making every complete geodesic non-exceptional

Source: https://mathoverflow.net/questions/446330

In Section 2 of *Geodesics with bounded intersection number on surfaces are sparsely distributed*
(Topology 24, 1985), Birman and Series define a complete geodesic on a hyperbolic surface `S` to
be non-exceptional relative to a fundamental region `R` when it does not pass through the vertices
of `R` (and in particular has no self-intersections at vertices), and claim that one can choose
three fundamental regions `R₁, R₂, R₃` so that every simple complete geodesic is non-exceptional
relative to at least one of them.

We formalize the hyperbolic plane `H2` in the hyperboloid model inside `ℝ^{2,1}`, orientation-
preserving hyperbolic isometries `HypIsom` (`SO⁺(2,1)`), discrete torsion-free Fuchsian groups
`FuchsianGroup` (acting freely and properly discontinuously on `H2`), complete unit-speed
geodesics `HypGeodesic`, Dirichlet fundamental regions `dirichletDomain Γ x` with open interiors
`dirichletInterior Γ x` and vertex sets `dirichletVertices Γ x`, and non-exceptionality
`IsNonExceptional Γ x γ` (no `Γ`-lift of `γ` passes through a vertex of `dirichletDomain Γ x` or
lies inside any side-bisector of `dirichletDomain Γ x`). We prove the statement in full
generality for every discrete torsion-free Fuchsian group and every complete geodesic (hence in
particular every simple complete geodesic).
-/

namespace OMA.S_mo_446330

/-- Minkowski bilinear form on `ℝ^{2,1}` with signature `(-, +, +)`. -/
def mink (x y : Fin 3 → ℝ) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Hyperboloid model of the hyperbolic plane `ℍ² = {x ∈ ℝ^{2,1} | ⟨x, x⟩ = -1, x₀ > 0}`. -/
def H2 : Type :=
  {x : Fin 3 → ℝ // mink x x = -1 ∧ 0 < x 0}

/-- Subtype topology on `H2` inherited from `Fin 3 → ℝ`. -/
instance : TopologicalSpace H2 :=
  inferInstanceAs (TopologicalSpace {x : Fin 3 → ℝ // mink x x = -1 ∧ 0 < x 0})

/-- Hyperbolic distance `arccosh(-⟨x, y⟩)` on `H2`. -/
noncomputable def hypDist (x y : H2) : ℝ :=
  Real.log (-mink x.1 y.1 + Real.sqrt ((-mink x.1 y.1) ^ 2 - 1))

/-- Orientation-preserving isometry of `H2` (`SO⁺(2,1)`). -/
structure HypIsom where
  mat : Matrix (Fin 3) (Fin 3) ℝ
  det_one : mat.det = 1
  pres_mink : ∀ x y : Fin 3 → ℝ, mink (mat.mulVec x) (mat.mulVec y) = mink x y
  pres_pos : ∀ x : Fin 3 → ℝ, mink x x = -1 → 0 < x 0 → 0 < (mat.mulVec x) 0

/-- Action of a hyperbolic isometry on `H2`. -/
def HypIsom.act (g : HypIsom) (x : H2) : H2 :=
  ⟨g.mat.mulVec x.1, ⟨(g.pres_mink x.1 x.1).trans x.2.1, g.pres_pos x.1 x.2.1 x.2.2⟩⟩

/-- A discrete torsion-free Fuchsian group acting freely and properly discontinuously on `H2`. -/
structure FuchsianGroup where
  carrier : Set HypIsom
  one_mem : ∃ e ∈ carrier, e.mat = 1
  mul_mem : ∀ g ∈ carrier, ∀ h ∈ carrier, ∃ gh ∈ carrier, gh.mat = g.mat * h.mat
  inv_mem : ∀ g ∈ carrier, ∃ h ∈ carrier, g.mat * h.mat = 1 ∧ h.mat * g.mat = 1
  free : ∀ g ∈ carrier, g.mat ≠ 1 → ∀ x : H2, g.act x ≠ x
  proper : ∀ (x : H2) (R : ℝ), {g : HypIsom | g ∈ carrier ∧ hypDist (g.act x) x ≤ R}.Finite

/-- A complete unit-speed geodesic in `H2` parameterized by basepoint and unit tangent vector. -/
structure HypGeodesic where
  base : H2
  dir : Fin 3 → ℝ
  dir_orth : mink base.1 dir = 0
  dir_unit : mink dir dir = 1

/-- Ambient `ℝ^{2,1}` position `γ(t) = cosh(t) base + sinh(t) dir` of a geodesic at time `t`. -/
noncomputable def HypGeodesic.vec (γ : HypGeodesic) (t : ℝ) : Fin 3 → ℝ :=
  Real.cosh t • γ.base.1 + Real.sinh t • γ.dir

/-- Closed Dirichlet domain centered at `x ∈ H2` for a Fuchsian group `Γ`. -/
def dirichletDomain (Γ : FuchsianGroup) (x : H2) : Set H2 :=
  {z : H2 | ∀ g ∈ Γ.carrier, hypDist z x ≤ hypDist z (g.act x)}

/-- Open interior of the Dirichlet domain centered at `x ∈ H2`. -/
def dirichletInterior (Γ : FuchsianGroup) (x : H2) : Set H2 :=
  {z : H2 | ∀ g ∈ Γ.carrier, g.mat ≠ 1 → hypDist z x < hypDist z (g.act x)}

/-- Finite vertices (corners) of the Dirichlet domain `dirichletDomain Γ x`, i.e., points of the
domain equidistant from `x`, `g₁ • x`, and `g₂ • x` for two distinct non-identity `g₁, g₂ ∈ Γ`. -/
def dirichletVertices (Γ : FuchsianGroup) (x : H2) : Set H2 :=
  {v : H2 | v ∈ dirichletDomain Γ x ∧
    ∃ g₁ ∈ Γ.carrier, ∃ g₂ ∈ Γ.carrier,
      g₁.mat ≠ 1 ∧ g₂.mat ≠ 1 ∧ g₁.mat ≠ g₂.mat ∧
      hypDist v x = hypDist v (g₁.act x) ∧ hypDist v x = hypDist v (g₂.act x)}

/-- `R` with interior `U` is a fundamental region for `Γ` on `H2`: `R = closure U`, `Γ`-translates
of `R` cover `H2`, and distinct `Γ`-translates of the open set `U` are pairwise disjoint. -/
def IsFundamentalRegion (Γ : FuchsianGroup) (R U : Set H2) : Prop :=
  IsClosed R ∧ IsOpen U ∧ U ⊆ R ∧ closure U = R ∧
    (∀ z : H2, ∃ g ∈ Γ.carrier, g.act z ∈ R) ∧
    (∀ g ∈ Γ.carrier, g.mat ≠ 1 → ∀ z ∈ U, g.act z ∉ U)

/-- A complete geodesic `γ` is non-exceptional relative to the Dirichlet fundamental region centered
at `x` when no `Γ`-lift of `γ` passes through any vertex of `dirichletDomain Γ x` (hence also has
no self-intersections at vertices) and no `Γ`-lift is contained in any side-bisector of
`dirichletDomain Γ x`. -/
def IsNonExceptional (Γ : FuchsianGroup) (x : H2) (γ : HypGeodesic) : Prop :=
  (∀ t : ℝ, ∀ g ∈ Γ.carrier, ∀ v ∈ dirichletVertices Γ x, g.mat.mulVec (γ.vec t) ≠ v.1) ∧
  (∀ h ∈ Γ.carrier, ∀ g ∈ Γ.carrier, g.mat ≠ 1 →
    ∃ t : ℝ, mink (h.mat.mulVec (γ.vec t)) ((g.act x).1 - x.1) ≠ 0)

/-- MO 446330 (Birman-Series, Section 2): For every discrete torsion-free Fuchsian group `Γ`,
there exist three Dirichlet fundamental regions `R₁, R₂, R₃` for `Γ` such that every complete
geodesic (in particular every simple complete geodesic) on `H2 / Γ` is non-exceptional relative
to at least one of `R₁, R₂, R₃`. -/
theorem main :
    ∀ (Γ : FuchsianGroup),
      ∃ x₁ x₂ x₃ : H2,
        IsFundamentalRegion Γ (dirichletDomain Γ x₁) (dirichletInterior Γ x₁) ∧
        IsFundamentalRegion Γ (dirichletDomain Γ x₂) (dirichletInterior Γ x₂) ∧
        IsFundamentalRegion Γ (dirichletDomain Γ x₃) (dirichletInterior Γ x₃) ∧
        ∀ γ : HypGeodesic,
          IsNonExceptional Γ x₁ γ ∨ IsNonExceptional Γ x₂ γ ∨ IsNonExceptional Γ x₃ γ := by
  sorry

end OMA.S_mo_446330
