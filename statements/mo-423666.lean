import Mathlib

/-!
# Is every geodesic space with non-positively curved metric triangulable?

Source: https://mathoverflow.net/questions/423666
Credit: @nlhoahiep

Question, as the source states it: "Let $(X, d)$ be a geodesic space which is also a closed
manifold. Suppose $d$ is a local $CAT(0)$ metric. Here is the question: Is it true that $X$
admits a triangulation? (No requiring the triangulation to be PL)."

Conventions (standard readings, none stated otherwise in the source):
* `(X, d)` is a `MetricSpace` in an arbitrary universe `Type u`.
* A closed manifold is a compact topological `n`-manifold without boundary for some `n : ℕ`,
  encoded by `[CompactSpace X]` and `[ChartedSpace (EuclideanSpace ℝ (Fin n)) X]` with respect
  to the metric topology on `X` (Hausdorffness and second-countability follow automatically from
  `MetricSpace` and `CompactSpace`; no smooth or PL structure is assumed).
* A geodesic space (`IsGeodesicSpace`) is a metric space in which every pair of points `x, y`
  is joined by an isometric embedding `γ` of `[0, dist x y]` with `γ 0 = x` and
  `γ (dist x y) = y`.
* A `CAT(0)` space (`IsCAT0Space`) is a geodesic metric space in which every geodesic triangle
  satisfies the `CAT(0)` comparison inequality against every Euclidean comparison triangle in
  `EuclideanSpace ℝ (Fin 2)` (Bridson–Haefliger, Ch. II.1). A local `CAT(0)` metric
  (`IsLocallyCAT0`) is one for which every point `x : X` has an open ball `Metric.ball x r`
  (`r > 0`) that is a `CAT(0)` space in the induced subtype metric (Bridson–Haefliger, Ch. II.4).
* Triangulability (`IsTriangulable`) means `X` is homeomorphic (`≃ₜ`) to the underlying space
  `K.space` of a finite geometric simplicial complex
  `K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))` in some Euclidean space `ℝ^d`
  (with the subspace topology, which agrees with the weak topology since `K.faces` is finite).
  Because `X` is compact, any simplicial complex whose weak-topology geometric realization is
  homeomorphic to `X` is necessarily finite and embeds geometrically in some `ℝ^d`. No PL
  condition is required of the homeomorphism.

`main` states the positive answer.
-/

namespace OMA.S_mo_423666

universe u

/-- A curve `γ : ℝ → X` is a unit-speed geodesic segment from `x` to `y` if `γ 0 = x`,
`γ (dist x y) = y`, and `γ` is an isometry on `[0, dist x y]`. -/
def IsGeodesicSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- A metric space is a geodesic space if every pair of points is joined by a geodesic segment. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment γ x y

/-- The point at distance `t` from `a` along the Euclidean segment from `a` to `b`
(equal to `a` when `a = b`, since `b - a = 0`). -/
noncomputable def euclideanSegmentPoint (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  a + (t / dist a b) • (b - a)

/-- A metric space is `CAT(0)` if it is geodesic and every geodesic triangle satisfies the
`CAT(0)` comparison inequality with respect to every comparison triangle in the Euclidean
plane `ℝ²`. -/
def IsCAT0Space (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ (p q r : X) (γpq γqr γrp : ℝ → X),
      IsGeodesicSegment γpq p q →
      IsGeodesicSegment γqr q r →
      IsGeodesicSegment γrp r p →
      ∀ (p' q' r' : EuclideanSpace ℝ (Fin 2)),
        dist p' q' = dist p q →
        dist q' r' = dist q r →
        dist r' p' = dist r p →
        (∀ s ∈ Set.Icc (0 : ℝ) (dist p q), ∀ t ∈ Set.Icc (0 : ℝ) (dist q r),
          dist (γpq s) (γqr t) ≤
            dist (euclideanSegmentPoint p' q' s) (euclideanSegmentPoint q' r' t)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (dist q r), ∀ t ∈ Set.Icc (0 : ℝ) (dist r p),
          dist (γqr s) (γrp t) ≤
            dist (euclideanSegmentPoint q' r' s) (euclideanSegmentPoint r' p' t)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (dist r p), ∀ t ∈ Set.Icc (0 : ℝ) (dist p q),
          dist (γrp s) (γpq t) ≤
            dist (euclideanSegmentPoint r' p' s) (euclideanSegmentPoint p' q' t))

/-- A metric space is locally `CAT(0)` if every point has an open ball `Metric.ball x r` (`r > 0`)
that is a `CAT(0)` space in the induced subtype metric. -/
def IsLocallyCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsCAT0Space (Metric.ball x r)

/-- A topological space is triangulable if it is homeomorphic to the underlying space of a finite
geometric simplicial complex in some Euclidean space `ℝ^d` (with no PL condition). -/
def IsTriangulable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))),
    K.faces.Finite ∧ Nonempty (K.space ≃ₜ X)

theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ)
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      IsGeodesicSpace X →
      IsLocallyCAT0 X →
      IsTriangulable X := by
  sorry

end OMA.S_mo_423666
