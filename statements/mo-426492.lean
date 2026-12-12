import Mathlib

/-!
# Is the normalized Ricci flow real analytic in the time variable?

Source: https://mathoverflow.net/questions/426492
Credit: @treybeathard-jpg

Ricci and volume are given by their coordinate formulas. Positive-time
analyticity is in the uniform norm on continuous metric tensors, expressed
on compact chart subsets. At the initial time the counterexample already
fails for evaluation on one tangent vector of a convex embedded sphere.
-/

namespace OMA.S_mo_426492

open Set Filter MeasureTheory Function Topology
open scoped Manifold ENat BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
abbrev Time (T : ℝ) := Ico (0 : ℝ) T

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

abbrev MetricFamily (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  ℝ → (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

-- The coordinate definitions use the same convention as the Ricci formulas in MO 421532.
noncomputable def metricInChart (g : MetricFamily n M) (t : ℝ) (a : M) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let chart := chartAt (E n) a
  let d := mfderiv (𝓡 n) (𝓡 n) chart.symm z
  fun i j => g t (chart.symm z) (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))

def SmoothMetric (T : ℝ) (g : MetricFamily n M) : Prop :=
  (∀ t ∈ Time T, ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
    g t x u v = g t x v u ∧ (u ≠ 0 → 0 < g t x u u)) ∧
  ∀ (a : M) (i j : Fin n),
    ContDiffOn ℝ smooth (fun p : ℝ × E n => metricInChart g p.1 a p.2 i j)
      (Time T ×ˢ (chartAt (E n) a).target)

noncomputable def partialDerivative (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def christoffel (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (z : E n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g z)⁻¹ k l *
    (partialDerivative i (fun w => g w j l) z +
     partialDerivative j (fun w => g w i l) z -
     partialDerivative l (fun w => g w i j) z)

noncomputable def ricci (g : E n → Matrix (Fin n) (Fin n) ℝ) (z : E n)
    (i j : Fin n) : ℝ :=
  ∑ k, (partialDerivative k (fun w => christoffel g w k i j) z -
        partialDerivative j (fun w => christoffel g w k i k) z +
        ∑ l, (christoffel g z k k l * christoffel g z l i j -
              christoffel g z k j l * christoffel g z l i k))

noncomputable def scalarCurvature (g : MetricFamily n M) (t : ℝ) (x : M) : ℝ :=
  let z := chartAt (E n) x x
  let G := metricInChart g t x
  ∑ i, ∑ j, (G z)⁻¹ i j * ricci G z i j

def SolvesRicciFlow (T : ℝ) (g : MetricFamily n M) : Prop :=
  SmoothMetric T g ∧
    ∀ t ∈ Time T, ∀ (x : M) (i j : Fin n),
      let z := chartAt (E n) x x
      HasDerivWithinAt (fun s => metricInChart g s x z i j)
        (-2 * ricci (metricInChart g t x) z i j) (Time T) t

/-- Riemannian volume has density √det(gᵢⱼ) with respect to coordinate Lebesgue measure. -/
def IsMetricVolume [MeasurableSpace M] (T : ℝ) (g : MetricFamily n M)
    (μ : ℝ → Measure M) : Prop :=
  ∀ t ∈ Time T, 0 < μ t univ ∧ μ t univ < ⊤ ∧
    ∀ x : M,
      let C := chartAt (E n) x
      Measure.map C ((μ t).restrict C.source) =
        (volume.restrict C.target).withDensity
          (fun z => ENNReal.ofReal (Real.sqrt (metricInChart g t x z).det))

def SolvesNormalizedRicciFlow [MeasurableSpace M] (T : ℝ) (g : MetricFamily n M)
    (μ : ℝ → Measure M) : Prop :=
  SmoothMetric T g ∧ IsMetricVolume T g μ ∧
    ∀ t ∈ Time T, ∀ (x : M) (i j : Fin n),
      let z := chartAt (E n) x x
      let average := (∫ y, scalarCurvature g t y ∂μ t) / (μ t univ).toReal
      HasDerivWithinAt (fun s => metricInChart g s x z i j)
        (-2 * ricci (metricInChart g t x) z i j +
          (2 / (n : ℝ)) * average * metricInChart g t x z i j) (Time T) t

/-- On a compact manifold this chartwise condition is analyticity in the space
of continuous tensor fields with the uniform norm. -/
def UniformAnalyticAt (T : ℝ) (g : MetricFamily n M) (t : ℝ) : Prop :=
  ∀ (a : M) (i j : Fin n) (K : Set (E n)), IsCompact K →
    K ⊆ (chartAt (E n) a).target →
    ∃ u : ℝ → BoundedContinuousFunction K ℝ,
      (∀ s ∈ Time T, ∀ z : K, u s z = metricInChart g s a z.1 i j) ∧
      AnalyticWithinAt ℝ u (Time T) t

abbrev Sphere := Metric.sphere (0 : E 3) 1

def ConvexEmbedding (e : Sphere → E 3) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) smooth e ∧ IsEmbedding e ∧
    (∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) e x)) ∧
    ∃ C : Set (E 3), IsCompact C ∧ StrictConvex ℝ C ∧ (interior C).Nonempty ∧ range e = frontier C

def InitiallyInduced (e : Sphere → E 3) (g : MetricFamily 2 Sphere) : Prop :=
  ∀ (x : Sphere) (u v : TangentSpace (𝓡 2) x),
    let d := mfderiv (𝓡 2) (𝓡 3) e x
    g 0 x u v = inner ℝ (show E 3 from d u) (show E 3 from d v)

/-- The same convex embedded initial metric can fail for both flow equations. -/
def EndpointCounterexample : Prop :=
  ∃ (T : ℝ) (e : Sphere → E 3) (g h : MetricFamily 2 Sphere)
    (μ : ℝ → Measure Sphere) (x : Sphere) (v : TangentSpace (𝓡 2) x),
    0 < T ∧ ConvexEmbedding e ∧ InitiallyInduced e g ∧ InitiallyInduced e h ∧
    SolvesRicciFlow T g ∧ SolvesNormalizedRicciFlow T h μ ∧
    ¬ AnalyticWithinAt ℝ (fun t => g t x v v) (Time T) 0 ∧
    ¬ AnalyticWithinAt ℝ (fun t => h t x v v) (Time T) 0

theorem main :
    (∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [Nonempty M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) smooth M]
      [MeasurableSpace M] [BorelSpace M], 0 < n →
      ∀ (T : ℝ) (g : MetricFamily n M) (μ : ℝ → Measure M), 0 < T →
        SolvesNormalizedRicciFlow T g μ → ∀ t ∈ Ioo 0 T, UniformAnalyticAt T g t) ∧
    EndpointCounterexample := by
  sorry

end OMA.S_mo_426492
