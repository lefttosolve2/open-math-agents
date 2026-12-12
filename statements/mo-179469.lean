import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Manifold Bundle
open scoped Bundle ContDiff

namespace OMA.S_mo_179469

/-- Smoothness of a vector field on a manifold `M` modeled on `EuclideanSpace ℝ (Fin n)`. -/
def IsSmoothVectorField (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x : M => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))

/-- Directional derivative `X(f)` of `f : M → ℝ` along a vector field `X`. -/
noncomputable def dirDeriv (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (X : (x : M) → TangentSpace (𝓡 n) x) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv (𝓡 n) 𝓘(ℝ) f x (X x)

/-- `Z` is the Lie bracket `[X, Y]` of vector fields `X` and `Y`. -/
def IsLieBracket (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  IsSmoothVectorField n Z ∧
    ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f →
      ∀ x : M, dirDeriv n Z f x =
        dirDeriv n X (dirDeriv n Y f) x - dirDeriv n Y (dirDeriv n X f) x

/-- `conn` is the Levi-Civita connection on smooth vector fields of `(M, g)`: `C^∞(M)`-linear in
the first argument, `ℝ`-linear and satisfying the Leibniz rule in the second argument, compatible
with the Riemannian metric, and torsion-free (`∇_X Y - ∇_Y X = [X, Y]`). -/
def IsLeviCivitaConnection (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x)) : Prop :=
  (∀ X Y, IsSmoothVectorField n X → IsSmoothVectorField n Y →
    IsSmoothVectorField n (conn X Y)) ∧
  (∀ X₁ X₂ Y, IsSmoothVectorField n X₁ → IsSmoothVectorField n X₂ → IsSmoothVectorField n Y →
    conn (X₁ + X₂) Y = conn X₁ Y + conn X₂ Y) ∧
  (∀ (f : M → ℝ) X Y, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f →
    IsSmoothVectorField n X → IsSmoothVectorField n Y →
    conn (fun x => f x • X x) Y = fun x => f x • conn X Y x) ∧
  (∀ X Y₁ Y₂, IsSmoothVectorField n X → IsSmoothVectorField n Y₁ → IsSmoothVectorField n Y₂ →
    conn X (Y₁ + Y₂) = conn X Y₁ + conn X Y₂) ∧
  (∀ (f : M → ℝ) X Y, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f →
    IsSmoothVectorField n X → IsSmoothVectorField n Y →
    conn X (fun x => f x • Y x) =
      fun x => dirDeriv n X f x • Y x + f x • conn X Y x) ∧
  (∀ X Y Z, IsSmoothVectorField n X → IsSmoothVectorField n Y → IsSmoothVectorField n Z →
    ∀ x : M, dirDeriv n X (fun y => inner ℝ (Y y) (Z y)) x =
      inner ℝ (conn X Y x) (Z x) + inner ℝ (Y x) (conn X Z x)) ∧
  (∀ X Y, IsSmoothVectorField n X → IsSmoothVectorField n Y →
    IsLieBracket n X Y (conn X Y - conn Y X))

/-- Velocity vector field `γ'(t) ∈ T_{γ(t)} M` of a curve `γ : ℝ → M`. -/
noncomputable def curveVelocity (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (γ : ℝ → M) (t : ℝ) : TangentSpace (𝓡 n) (γ t) :=
  mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)

/-- Smoothness of a vector field `V` along a curve `γ : ℝ → M`. -/
def IsSmoothAlong (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {γ : ℝ → M} (V : (t : ℝ) → TangentSpace (𝓡 n) (γ t)) : Prop :=
  ContMDiff 𝓘(ℝ) (𝓡 n).tangent ∞ (fun t => (⟨γ t, V t⟩ : TangentBundle (𝓡 n) M))

/-- `D` is the induced covariant derivative `D/dt` along a smooth curve `γ : ℝ → M`. -/
def IsCovDerivAlong (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x))
    (γ : ℝ → M)
    (D : ((t : ℝ) → TangentSpace (𝓡 n) (γ t)) →
      ((t : ℝ) → TangentSpace (𝓡 n) (γ t))) : Prop :=
  (∀ V, IsSmoothAlong n V → IsSmoothAlong n (D V)) ∧
  (∀ V₁ V₂, IsSmoothAlong n V₁ → IsSmoothAlong n V₂ →
    ∀ t, D (fun s => V₁ s + V₂ s) t = D V₁ t + D V₂ t) ∧
  (∀ (f : ℝ → ℝ) V, ContDiff ℝ ∞ f → IsSmoothAlong n V →
    ∀ t, D (fun s => f s • V s) t = deriv f t • V t + f t • D V t) ∧
  (∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
    IsSmoothVectorField n X → IsSmoothVectorField n Y →
    ∀ t, X (γ t) = curveVelocity n γ t →
      D (fun s => Y (γ s)) t = conn X Y (γ t))

/-- A smooth geodesic `γ : ℝ → M`, satisfying `Dγ'/dt = 0`. -/
def IsGeodesic (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x))
    (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧
    ∃ D, IsCovDerivAlong n conn γ D ∧ ∀ t : ℝ, D (curveVelocity n γ) t = 0

/-- A closed geodesic: a non-constant periodic geodesic `γ : ℝ → M`. -/
def IsClosedGeodesic (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x))
    (γ : ℝ → M) : Prop :=
  IsGeodesic n conn γ ∧ (∃ t : ℝ, curveVelocity n γ t ≠ 0) ∧
    ∃ T : ℝ, 0 < T ∧ Function.Periodic γ T

/-- Pointwise Riemann curvature relation `w = R(u, v)z` at `x ∈ M`, where
`R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
def IsRiemannCurvatureAt (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x))
    (x : M) (u v z w : TangentSpace (𝓡 n) x) : Prop :=
  ∀ X Y Z : (y : M) → TangentSpace (𝓡 n) y,
    IsSmoothVectorField n X → IsSmoothVectorField n Y → IsSmoothVectorField n Z →
    X x = u → Y x = v → Z x = z →
      w = conn X (conn Y Z) x - conn Y (conn X Z) x - conn (conn X Y - conn Y X) Z x

/-- A smooth Jacobi field `J` along `γ : ℝ → M`, solving `D²J/dt² + R(J, γ')γ' = 0`. -/
def IsJacobiField (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x))
    (γ : ℝ → M) (J : (t : ℝ) → TangentSpace (𝓡 n) (γ t)) : Prop :=
  IsSmoothAlong n J ∧
    ∃ D, IsCovDerivAlong n conn γ D ∧
      ∀ t : ℝ, IsRiemannCurvatureAt n conn (γ t) (J t) (curveVelocity n γ t)
        (curveVelocity n γ t) (-D (D J) t)

/-- `(M, g)` has a focal point (of a geodesic `σ` along an orthogonal geodesic `γ`): there exist
non-constant geodesics `σ, γ : ℝ → M` meeting orthogonally at `σ 0 = γ 0`, a non-zero normal
`σ`-Jacobi field `J` along `γ` (`J 0 ∈ ℝ • σ'(0)` and `(DJ)(0) ⊥ σ'(0), γ'(0)`), and `t₀ > 0`
with `J t₀ = 0`. -/
def HasFocalPoint (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    (conn : ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x) →
      ((x : M) → TangentSpace (𝓡 n) x)) : Prop :=
  ∃ σ γ : ℝ → M, IsGeodesic n conn σ ∧ IsGeodesic n conn γ ∧
    curveVelocity n σ 0 ≠ 0 ∧ curveVelocity n γ 0 ≠ 0 ∧
    ∃ h0 : σ 0 = γ 0,
      let w : TangentSpace (𝓡 n) (γ 0) :=
        Eq.rec (motive := fun x _ => TangentSpace (𝓡 n) x) (curveVelocity n σ 0) h0
      inner ℝ (curveVelocity n γ 0) w = 0 ∧
      ∃ (J : (t : ℝ) → TangentSpace (𝓡 n) (γ t))
        (D : ((t : ℝ) → TangentSpace (𝓡 n) (γ t)) → ((t : ℝ) → TangentSpace (𝓡 n) (γ t))),
        IsJacobiField n conn γ J ∧ IsCovDerivAlong n conn γ D ∧
        (∃ t : ℝ, J t ≠ 0) ∧
        (∃ c : ℝ, J 0 = c • w) ∧
        inner ℝ (D J 0) w = 0 ∧
        inner ℝ (D J 0) (curveVelocity n γ 0) = 0 ∧
        ∃ t₀ : ℝ, 0 < t₀ ∧ J t₀ = 0

/-- In a complete connected smooth Riemannian manifold `(M, g)`, if `(M, g)` has a focal point,
must there exist a closed geodesic in `(M, g)` and a non-zero, periodic, non-constant (i.e. not
covariantly constant) Jacobi field along it? -/
theorem main :
    ∀ (n : ℕ) (M : Type)
      [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M]
      (conn : ((x : M) → TangentSpace (𝓡 n) x) →
        ((x : M) → TangentSpace (𝓡 n) x) →
        ((x : M) → TangentSpace (𝓡 n) x)),
      IsLeviCivitaConnection n conn →
      HasFocalPoint n conn →
      ∃ (γ : ℝ → M) (J : (t : ℝ) → TangentSpace (𝓡 n) (γ t)),
        IsClosedGeodesic n conn γ ∧
        IsJacobiField n conn γ J ∧
        (∃ t : ℝ, J t ≠ 0) ∧
        (∃ T : ℝ, 0 < T ∧ Function.Periodic
          (fun t => (⟨γ t, J t⟩ : TangentBundle (𝓡 n) M)) T) ∧
        (∃ D, IsCovDerivAlong n conn γ D ∧ ∃ t : ℝ, D J t ≠ 0) := by
  sorry

end OMA.S_mo_179469
