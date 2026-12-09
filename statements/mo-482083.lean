import Mathlib

/-!
# Riemannian metrics realizable as hypersurfaces both in Euclidean and spherical spaces

Source: https://mathoverflow.net/questions/482083

Let `n ≥ 3` and `r > 0`. We consider smooth Riemannian metrics on the `n`-sphere `S^n` that admit
smooth isometric embeddings both into `(n + 1)`-dimensional Euclidean space `ℝ^{n+1}` and into the
`(n + 1)`-dimensional standard sphere `S^{n+1}(r) ⊂ ℝ^{n+2}` of radius `r`, with special focus on
non-trivial metrics (not isometric to any standard round sphere of radius `ρ > 0`) for which both
embeddings produce convex hypersurfaces.

We state that for every `n ≥ 3` and `r > 0`:
1. there exist non-trivial smooth Riemannian metrics on `S^n` admitting smooth isometric embeddings
   as strictly convex hypersurfaces into both `ℝ^{n+1}` and `S^{n+1}(r)`, and
2. both the isometry classes of all doubly-embeddable smooth Riemannian metrics on `S^n` and the
   isometry classes of non-trivial doubly-convex-embeddable such metrics have exact cardinality
   equal to the continuum `𝔠 = #ℝ`.
-/

namespace OMA.S_mo_482083

/-- The `m`-dimensional Euclidean space `ℝ^m`. -/
abbrev Euc (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m)

/-- The unit `n`-sphere as a subset of `ℝ^{n+1}`. -/
def UnitSphereSet (n : ℕ) : Set (Euc (n + 1)) :=
  {x : Euc (n + 1) | ‖x‖ = 1}

/-- The unit `n`-sphere `S^n ⊂ ℝ^{n+1}`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  {x : Euc (n + 1) // ‖x‖ = 1}

/-- Tangent vector predicate at `x ∈ S^n`. -/
def IsTangent {n : ℕ} (x v : Euc (n + 1)) : Prop :=
  @inner ℝ _ _ x v = 0

/-- Tangent vectors to `S^n` at `x`. -/
abbrev TangentVec {n : ℕ} (x : UnitSphere n) : Type :=
  {v : Euc (n + 1) // IsTangent x.1 v}

/-- A smooth Riemannian metric on the unit `n`-sphere `S^n`. -/
structure SmoothRiemannianMetric (n : ℕ) where
  eval : (x : UnitSphere n) → TangentVec x → TangentVec x → ℝ
  symm : ∀ (x : UnitSphere n) (u v : TangentVec x), eval x u v = eval x v u
  pos_def : ∀ (x : UnitSphere n) (u : TangentVec x), u.1 ≠ 0 → 0 < eval x u u
  smooth : ∃ (U : Set (Euc (n + 1)))
      (B : Euc (n + 1) → Euc (n + 1) →L[ℝ] Euc (n + 1) →L[ℝ] ℝ),
      IsOpen U ∧ UnitSphereSet n ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) B U ∧
      ∀ (x : UnitSphere n) (u v : TangentVec x), eval x u v = B x.1 u.1 v.1

/-- `ψ` is a smooth Riemannian isometry from `(S^n, g₁)` to `(S^n, g₂)`. -/
def IsSmoothIsometry {n : ℕ} (g₁ g₂ : SmoothRiemannianMetric n)
    (ψ : UnitSphere n ≃ UnitSphere n) : Prop :=
  ∃ (U V : Set (Euc (n + 1))) (Ψ Φ : Euc (n + 1) → Euc (n + 1)),
    IsOpen U ∧ IsOpen V ∧
    UnitSphereSet n ⊆ U ∧ UnitSphereSet n ⊆ V ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Ψ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ V ∧
    (∀ x : UnitSphere n, Ψ x.1 = (ψ x).1) ∧
    (∀ x : UnitSphere n, Φ x.1 = (ψ.symm x).1) ∧
    (∀ (x : UnitSphere n) (u v : TangentVec x),
      ∃ (du dv : TangentVec (ψ x)),
        du.1 = fderiv ℝ Ψ x.1 u.1 ∧ dv.1 = fderiv ℝ Ψ x.1 v.1 ∧
        g₂.eval (ψ x) du dv = g₁.eval x u v)

/-- Two smooth Riemannian metrics on `S^n` are isometric. -/
def AreIsometric {n : ℕ} (g₁ g₂ : SmoothRiemannianMetric n) : Prop :=
  ∃ ψ : UnitSphere n ≃ UnitSphere n, IsSmoothIsometry g₁ g₂ ψ

/-- `g` is the standard round metric of radius `ρ > 0` on `S^n`. -/
def IsRoundMetric (n : ℕ) (ρ : ℝ) (g : SmoothRiemannianMetric n) : Prop :=
  0 < ρ ∧ ∀ (x : UnitSphere n) (u v : TangentVec x),
    g.eval x u v = ρ ^ 2 * @inner ℝ _ _ u.1 v.1

/-- `g` is trivial if it is isometric to the standard round sphere of some radius `ρ > 0`. -/
def IsTrivialMetric (n : ℕ) (g : SmoothRiemannianMetric n) : Prop :=
  ∃ (ρ : ℝ) (g₀ : SmoothRiemannianMetric n), IsRoundMetric n ρ g₀ ∧ AreIsometric g g₀

/-- `F` is a smooth isometric embedding of `(S^n, g)` into `ℝ^{n+1}`. -/
def IsSmoothIsometricEmbeddingEuc {n : ℕ} (g : SmoothRiemannianMetric n)
    (F : Euc (n + 1) → Euc (n + 1)) : Prop :=
  (∃ U : Set (Euc (n + 1)), IsOpen U ∧ UnitSphereSet n ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) ∧
  Set.InjOn F (UnitSphereSet n) ∧
  (∀ (x : UnitSphere n) (u v : TangentVec x),
    @inner ℝ _ _ (fderiv ℝ F x.1 u.1) (fderiv ℝ F x.1 v.1) = g.eval x u v)

/-- `F(S^n)` is a strictly convex smooth hypersurface in `ℝ^{n+1}`. -/
def IsConvexHypersurfaceEuc {n : ℕ} (F : Euc (n + 1) → Euc (n + 1)) : Prop :=
  (∃ K : Set (Euc (n + 1)),
    Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    frontier K = F '' UnitSphereSet n) ∧
  (∀ x : UnitSphere n, ∃ ν : Euc (n + 1),
    ν ≠ 0 ∧
    (∀ u : TangentVec x, @inner ℝ _ _ ν (fderiv ℝ F x.1 u.1) = 0) ∧
    (∀ y : UnitSphere n, y ≠ x → @inner ℝ _ _ ν (F y.1 - F x.1) < 0))

/-- `G` is a smooth isometric embedding of `(S^n, g)` into `S^{n+1}(r) ⊂ ℝ^{n+2}`. -/
def IsSmoothIsometricEmbeddingSphere {n : ℕ} (r : ℝ) (g : SmoothRiemannianMetric n)
    (G : Euc (n + 1) → Euc (n + 2)) : Prop :=
  (∃ U : Set (Euc (n + 1)), IsOpen U ∧ UnitSphereSet n ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) G U) ∧
  (∀ x : UnitSphere n, ‖G x.1‖ = r) ∧
  Set.InjOn G (UnitSphereSet n) ∧
  (∀ (x : UnitSphere n) (u v : TangentVec x),
    @inner ℝ _ _ (fderiv ℝ G x.1 u.1) (fderiv ℝ G x.1 v.1) = g.eval x u v)

/-- `G(S^n)` is a strictly convex smooth hypersurface in `S^{n+1}(r) ⊂ ℝ^{n+2}`: it lies in an
open hemisphere and at every point lies strictly on one side of its tangent great `n`-sphere. -/
def IsConvexHypersurfaceSphere {n : ℕ} (G : Euc (n + 1) → Euc (n + 2)) : Prop :=
  (∃ e : Euc (n + 2), ‖e‖ = 1 ∧ ∀ x : UnitSphere n, 0 < @inner ℝ _ _ e (G x.1)) ∧
  (∀ x : UnitSphere n, ∃ ν : Euc (n + 2),
    ν ≠ 0 ∧
    @inner ℝ _ _ ν (G x.1) = 0 ∧
    (∀ u : TangentVec x, @inner ℝ _ _ ν (fderiv ℝ G x.1 u.1) = 0) ∧
    (∀ y : UnitSphere n, y ≠ x → @inner ℝ _ _ ν (G y.1) < 0))

/-- Smooth Riemannian metrics on `S^n` realizable as hypersurfaces in both `ℝ^{n+1}` and
`S^{n+1}(r)`. -/
def AdmissibleMetrics (n : ℕ) (r : ℝ) : Set (SmoothRiemannianMetric n) :=
  {g : SmoothRiemannianMetric n |
    (∃ F, IsSmoothIsometricEmbeddingEuc g F) ∧
    (∃ G, IsSmoothIsometricEmbeddingSphere r g G)}

/-- Non-trivial smooth Riemannian metrics on `S^n` realizable as strictly convex hypersurfaces in
both `ℝ^{n+1}` and `S^{n+1}(r)`. -/
def ConvexNonTrivialMetrics (n : ℕ) (r : ℝ) : Set (SmoothRiemannianMetric n) :=
  {g : SmoothRiemannianMetric n |
    ¬ IsTrivialMetric n g ∧
    (∃ F, IsSmoothIsometricEmbeddingEuc g F ∧ IsConvexHypersurfaceEuc F) ∧
    (∃ G, IsSmoothIsometricEmbeddingSphere r g G ∧ IsConvexHypersurfaceSphere G)}

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (r : ℝ), 0 < r →
      (ConvexNonTrivialMetrics n r).Nonempty ∧
      Cardinal.mk (Quot (fun g₁ g₂ : AdmissibleMetrics n r => AreIsometric g₁.1 g₂.1)) =
        Cardinal.continuum ∧
      Cardinal.mk (Quot (fun g₁ g₂ : ConvexNonTrivialMetrics n r => AreIsometric g₁.1 g₂.1)) =
        Cardinal.continuum := by
  sorry

end OMA.S_mo_482083
