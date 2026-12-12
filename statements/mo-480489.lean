import Mathlib

/-!
# Compactness of bounded-index solutions of the Yamabe problem

Source: https://mathoverflow.net/questions/480489
Credit: @treybeathard-jpg

The index is the Morse index of the Yamabe quotient on the unit critical-norm
slice. The statement includes unbounded sequences of index-zero solutions
on the round sphere and on the nonconformally round spheres in dimensions
at least 25. It also gives the index-energy comparison on each fixed
positive Yamabe conformal class.
-/

namespace OMA.S_mo_480489

open Set MeasureTheory Function
open scoped Manifold ENat BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

abbrev MetricTensor (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

noncomputable def metricInChart (g : MetricTensor n M) (a : M) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let chart := chartAt (E n) a
  let d := mfderiv (𝓡 n) (𝓡 n) chart.symm z
  fun i j => g (chart.symm z) (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))

def SmoothMetric (g : MetricTensor n M) : Prop :=
  (∀ (x : M) (u v : TangentSpace (𝓡 n) x), g x u v = g x v u ∧ (u ≠ 0 → 0 < g x u u)) ∧
  ∀ (a : M) (i j : Fin n),
    ContDiffOn ℝ smooth (fun z => metricInChart g a z i j) (chartAt (E n) a).target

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

noncomputable def scalarCurvature (g : MetricTensor n M) (x : M) : ℝ :=
  let z := chartAt (E n) x x
  let G := metricInChart g x
  ∑ i, ∑ j, (G z)⁻¹ i j * ricci G z i j

noncomputable def gradPair (g : MetricTensor n M) (u v : M → ℝ) (x : M) : ℝ :=
  let chart := chartAt (E n) x
  let z := chart x
  ∑ i, ∑ j, (metricInChart g x z)⁻¹ i j *
    partialDerivative i (u ∘ chart.symm) z * partialDerivative j (v ∘ chart.symm) z

variable [MeasurableSpace M]

/-- Riemannian volume, specified by its density in each chart. -/
def MetricVolume (g : MetricTensor n M) (μ : Measure M) : Prop :=
  0 < μ univ ∧ μ univ < ⊤ ∧ ∀ x : M,
    let C := chartAt (E n) x
    Measure.map C (μ.restrict C.source) =
      (volume.restrict C.target).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (metricInChart g x z).det))

noncomputable def coefficient (n : ℕ) : ℝ := 4 * ((n : ℝ) - 1) / ((n : ℝ) - 2)
noncomputable def criticalExponent (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)

noncomputable def energyPair (g : MetricTensor n M) (μ : Measure M) (u v : M → ℝ) : ℝ :=
  ∫ x, coefficient n * gradPair g u v x + scalarCurvature g x * u x * v x ∂μ

noncomputable def criticalMass (μ : Measure M) (u : M → ℝ) : ℝ :=
  ∫ x, |u x| ^ criticalExponent n ∂μ

abbrev SmoothFunction (u : M → ℝ) : Prop := ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) smooth u

def PositiveYamabe (g : MetricTensor n M) (μ : Measure M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : M → ℝ, SmoothFunction (n := n) u →
    c * criticalMass (n := n) μ u ^ (2 / criticalExponent n) ≤ energyPair g μ u u

/-- The weak Euler equation tests against arbitrary smooth functions. -/
def Solution (g : MetricTensor n M) (μ : Measure M) (u : M → ℝ) (ell : ℝ) : Prop :=
  SmoothFunction (n := n) u ∧ (∀ x, 0 < u x) ∧ criticalMass (n := n) μ u = 1 ∧
    ∀ v : M → ℝ, SmoothFunction (n := n) v →
      energyPair g μ u v = ell * ∫ x, (u x) ^ (criticalExponent n - 1) * v x ∂μ

/-- Half of the constrained Hessian on the tangent space at a normalized solution. -/
noncomputable def hessian (g : MetricTensor n M) (μ : Measure M)
    (u : M → ℝ) (ell : ℝ) (v : M → ℝ) : ℝ :=
  energyPair g μ v v - (criticalExponent n - 1) * ell *
    (∫ x, (u x) ^ (criticalExponent n - 2) * (v x)^2 ∂μ)

def HasNegativeDirections (g : MetricTensor n M) (μ : Measure M)
    (u : M → ℝ) (ell : ℝ) (k : ℕ) : Prop :=
  ∃ v : Fin k → (M → ℝ), LinearIndependent ℝ v ∧
    (∀ i, SmoothFunction (n := n) (v i) ∧ (∫ x, (u x) ^ (criticalExponent n - 1) * v i x ∂μ) = 0) ∧
    ∀ c : Fin k → ℝ, c ≠ 0 → hessian g μ u ell (∑ i, c i • v i) < 0

def IndexAtMost (g : MetricTensor n M) (μ : Measure M)
    (u : M → ℝ) (ell : ℝ) (m : ℕ) : Prop :=
  ¬ HasNegativeDirections g μ u ell (m + 1)

noncomputable def h1DistanceSquared (g : MetricTensor n M) (μ : Measure M)
    (u v : M → ℝ) : ℝ :=
  ∫ x, (u x - v x)^2 + gradPair g (u - v) (u - v) x ∂μ

def LocalMinimum (g : MetricTensor n M) (μ : Measure M) (u : M → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : M → ℝ, SmoothFunction (n := n) v → (∀ x, 0 < v x) →
    criticalMass (n := n) μ v = 1 → h1DistanceSquared g μ u v < δ ^ 2 →
    energyPair g μ u u ≤ energyPair g μ v v

abbrev Sphere (n : ℕ) := Metric.sphere (0 : E (n + 1)) 1

def RoundMetric (g : MetricTensor n (Sphere n)) : Prop :=
  ∀ (x : Sphere n) (u v : TangentSpace (𝓡 n) x),
    let d := mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : Sphere n → E (n + 1)) x
    g x u v = inner ℝ (show E (n + 1) from d u) (show E (n + 1) from d v)

def ConformallyRound (g : MetricTensor n (Sphere n)) : Prop :=
  ∃ (f : Sphere n ≃ₜ Sphere n) (ρ : Sphere n → ℝ),
    ContMDiff (𝓡 n) (𝓡 n) smooth f ∧ ContMDiff (𝓡 n) (𝓡 n) smooth f.symm ∧
    SmoothFunction (n := n) ρ ∧ (∀ x, 0 < ρ x) ∧
    ∀ (x : Sphere n) (u v : TangentSpace (𝓡 n) x),
      let d := mfderiv (𝓡 n) (𝓡 (n + 1)) (fun y : Sphere n => (f y).1) x
      g x u v = ρ x * inner ℝ (show E (n + 1) from d u) (show E (n + 1) from d v)

/-- An unbounded set in the uniform norm on one fixed background. -/
def UnboundedMinima (g : MetricTensor n (Sphere n)) (μ : Measure (Sphere n)) : Prop :=
  ∃ C : ℝ, ∀ B : ℝ, ∃ (u : Sphere n → ℝ) (ell : ℝ),
    Solution g μ u ell ∧ ell ≤ C ∧ LocalMinimum g μ u ∧ IndexAtMost g μ u ell 0 ∧
    ∃ x, B < u x

theorem main :
    (∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [Nonempty M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) smooth M]
      [MeasurableSpace M] [BorelSpace M], 3 ≤ n →
      ∀ (g : MetricTensor n M) (μ : Measure M),
        SmoothMetric g → MetricVolume g μ → PositiveYamabe g μ →
        ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (ell : ℝ), Solution g μ u ell →
          ∃ m : ℕ, HasNegativeDirections g μ u ell m ∧ IndexAtMost g μ u ell m ∧
            (1 + (m : ℝ)) ≤ C * (1 + ell ^ ((n : ℝ) / 2)) ∧
            (1 + ell ^ ((n : ℝ) / 2)) ≤ C * (1 + (m : ℝ))) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ (g : MetricTensor n (Sphere n)) (μ : Measure (Sphere n)),
      SmoothMetric g ∧ MetricVolume g μ ∧ PositiveYamabe g μ ∧ RoundMetric g ∧ UnboundedMinima g μ) ∧
    (∀ n : ℕ, 25 ≤ n → ∃ (g : MetricTensor n (Sphere n)) (μ : Measure (Sphere n)),
      SmoothMetric g ∧ MetricVolume g μ ∧ PositiveYamabe g μ ∧ ¬ ConformallyRound g ∧ UnboundedMinima g μ) := by
  sorry

end OMA.S_mo_480489
