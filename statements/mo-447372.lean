import Mathlib

/-!
# Circle-valued Steklov variational problem

Source: https://mathoverflow.net/questions/447372
Credit: @treybeathard-jpg

We embed the circle as the unit circle in ℂ and use zero complex mean.
The denominator is boundary area because all values have norm one. The mean
is taken either in the bulk, as displayed in the question, or on the boundary,
as in the usual Steklov definition. The manifold may be disconnected. The
weak equation uses the phase differential u₁ du₂ - u₂ du₁.
-/

namespace OMA.S_mo_447372

open Function MeasureTheory Set
open scoped ENat ENNReal Manifold BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

abbrev I (k : ℕ) := 𝓡∂ (k + 1)
abbrev T (k : ℕ) (x : M) [ChartedSpace (EuclideanHalfSpace (k + 1)) M] :=
  TangentSpace (I k) x

abbrev Metric (k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] :=
  (x : M) → T k x →L[ℝ] T k x →L[ℝ] ℝ

abbrev Differential (k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] :=
  (x : M) → T k x →L[ℝ] ℂ

noncomputable def e (j : Fin (k + 1)) : E (k + 1) := EuclideanSpace.single j 1

noncomputable def flatFace (k : ℕ) (z : E k) : E (k + 1) :=
  WithLp.toLp 2 (Fin.cons 0 (fun j => z j))

noncomputable def chartDerivative (a : M) (z : E (k + 1)) : E (k + 1) →L[ℝ]
    T k ((extChartAt (I k) a).symm z) :=
  let C := extChartAt (I k) a
  mfderivWithin (𝓡 (k + 1)) (I k) C.symm C.target z

noncomputable def metricInChart (g : Metric k M) (a : M) (z : E (k + 1)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let C := extChartAt (I k) a
  let d := chartDerivative a z
  fun i j => g (C.symm z) (d (e i)) (d (e j))

def SmoothMetric (g : Metric k M) : Prop :=
  (∀ (x : M) (v w : T k x), g x v w = g x w v ∧ (v ≠ 0 → 0 < g x v v)) ∧
  ∀ (a : M) (i j : Fin (k + 1)), ContDiffOn ℝ smooth
    (fun z => metricInChart g a z i j) (extChartAt (I k) a).target

noncomputable def boundaryMetricInChart (g : Metric k M) (a : M) (z : E k) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => metricInChart g a (flatFace k z) i.succ j.succ

/-- Volume and surface measure are the coordinate Lebesgue measures multiplied by
the square roots of the full and tangential metric determinants, respectively. -/
def MetricMeasures [MeasurableSpace M] (g : Metric k M) (μ σ : Measure M) : Prop :=
  0 < μ univ ∧ μ univ < ∞ ∧ 0 < σ univ ∧ σ univ < ∞ ∧
  σ ((I k).boundary M)ᶜ = 0 ∧
  ∀ a : M,
    let C := extChartAt (I k) a
    Measure.map C (μ.restrict C.source) =
      (volume.restrict C.target).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (metricInChart g a z).det)) ∧
    Measure.map C (σ.restrict C.source) =
      Measure.map (flatFace k)
        ((volume.restrict ((flatFace k) ⁻¹' C.target)).withDensity
          (fun z => ENNReal.ofReal (Real.sqrt (boundaryMetricInChart g a z).det)))

structure SobolevJet (k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] where
  val : M → ℂ
  trace : M → ℂ
  differential : Differential k M

noncomputable def differentialInChart (u : SobolevJet k M) (a : M) (z : E (k + 1))
    (j : Fin (k + 1)) : ℂ :=
  u.differential ((extChartAt (I k) a).symm z) (chartDerivative a z (e j))

/-- A single local integration by parts formula represents both the weak derivative
and the Sobolev trace. The outward Euclidean normal of the flat face is minus e₀. -/
def WeakJet (u : SobolevJet k M) : Prop :=
  ∀ a : M,
    let C := extChartAt (I k) a
    (∀ K : Set (E (k + 1)), IsCompact K → K ⊆ C.target →
      MemLp (u.val ∘ C.symm) 2 (volume.restrict K) ∧
      ∀ j, MemLp (fun z => differentialInChart u a z j) 2 (volume.restrict K)) ∧
    ∀ (j : Fin (k + 1)) (ψ : E (k + 1) → ℝ), ContDiff ℝ smooth ψ →
      HasCompactSupport ψ → tsupport ψ ∩ range (I k) ⊆ C.target →
      (∫ z in C.target, u.val (C.symm z) * (fderiv ℝ ψ z (e j) : ℂ) +
        differentialInChart u a z j * (ψ z : ℂ)) =
        if j = 0 then
          -(∫ z in (flatFace k) ⁻¹' C.target,
            u.trace (C.symm (flatFace k z)) * (ψ (flatFace k z) : ℂ))
        else 0

noncomputable def inverseMetric (g : Metric k M) (x : M) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (fun (i j : Fin (k + 1)) => g x (e i) (e j))⁻¹

noncomputable def energyDensity (g : Metric k M) (u : SobolevJet k M) (x : M) : ℝ :=
  ∑ i, ∑ j, inverseMetric g x i j *
    ((u.differential x (e i)).re * (u.differential x (e j)).re +
      (u.differential x (e i)).im * (u.differential x (e j)).im)

noncomputable def quotient [MeasurableSpace M] (g : Metric k M)
    (μ σ : Measure M) (u : SobolevJet k M) : ℝ :=
  (∫ x, energyDensity g u x ∂μ) / (σ univ).toReal

inductive MeanConvention where
  | bulk
  | boundary

def meanMeasure [MeasurableSpace M] (ρ : MeanConvention) (μ σ : Measure M) : Measure M :=
  match ρ with
  | .bulk => μ
  | .boundary => σ

def meanValues (ρ : MeanConvention) (u : SobolevJet k M) : M → ℂ :=
  match ρ with
  | .bulk => u.val
  | .boundary => u.trace

def Admissible [MeasurableSpace M] (ρ : MeanConvention) (g : Metric k M)
    (μ σ : Measure M) (u : SobolevJet k M) : Prop :=
  WeakJet u ∧ MemLp u.val 2 μ ∧ MemLp u.trace 2 σ ∧
    (∀ᵐ x ∂μ, ‖u.val x‖ = 1) ∧ (∀ᵐ x ∂σ, ‖u.trace x‖ = 1) ∧
    Integrable (energyDensity g u) μ ∧
    (∫ x, meanValues ρ u x ∂(meanMeasure ρ μ σ)) = 0

noncomputable def smoothJet (v : M → ℂ) : SobolevJet k M :=
  ⟨v, v, mfderiv (I k) (𝓘(ℝ, ℂ)) v⟩

/-- This weak scalar equation is the Neumann equation for any smooth local
phase. Under the bulk constraint its right-hand side is an interior source.
Under the boundary constraint the phase is harmonic inside and the right-hand
side is its normal derivative. -/
def PhaseEquation [MeasurableSpace M] (ρ : MeanConvention) (g : Metric k M)
    (μ σ : Measure M) (v : M → ℂ) : Prop :=
  ∃ multiplier : ℂ, ∀ ψ : M → ℝ, ContMDiff (I k) (𝓘(ℝ, ℝ)) smooth ψ →
    (∫ x, ∑ i, ∑ j, let d := (smoothJet v).differential x (e i)
      inverseMetric g x i j * ((v x).re * d.im - (v x).im * d.re) *
        (show ℝ from mfderiv (I k) (𝓘(ℝ, ℝ)) ψ x (e j)) ∂μ) =
    (∫ x, (-multiplier.re * (v x).im + multiplier.im * (v x).re) * ψ x ∂(meanMeasure ρ μ σ))

def Minimizer [MeasurableSpace M] (ρ : MeanConvention) (g : Metric k M)
    (μ σ : Measure M) (u : SobolevJet k M) : Prop :=
  Admissible ρ g μ σ u ∧
    ∀ w : SobolevJet k M, Admissible ρ g μ σ w → quotient g μ σ u ≤ quotient g μ σ w

def HasSmoothRepresentative [MeasurableSpace M] (ρ : MeanConvention) (g : Metric k M)
    (μ σ : Measure M) (u : SobolevJet k M) : Prop :=
  ∃ v : M → ℂ, ContMDiff (I k) (𝓘(ℝ, ℂ)) smooth v ∧ (∀ x, ‖v x‖ = 1) ∧
    u.val =ᵐ[μ] v ∧ u.trace =ᵐ[σ] v ∧ PhaseEquation ρ g μ σ v

def ComponentCancellation [MeasurableSpace M] (ρ : MeanConvention) (μ σ : Measure M) : Prop :=
  ∃ v : M → ℂ, IsLocallyConstant v ∧ (∀ x, ‖v x‖ = 1) ∧
    (∫ x, v x ∂(meanMeasure ρ μ σ)) = 0

theorem main :
    ∀ (k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
      [IsManifold (I k) smooth M] [MeasurableSpace M] [BorelSpace M]
      (g : Metric k M) (μ σ : Measure M), SmoothMetric g → MetricMeasures g μ σ →
      ∀ ρ : MeanConvention,
        (∃ u, Minimizer ρ g μ σ u) ∧
        ∀ u, Minimizer ρ g μ σ u →
          HasSmoothRepresentative ρ g μ σ u ∧
          (0 < quotient g μ σ u ↔ ¬ ComponentCancellation ρ μ σ) := by
  sorry

end OMA.S_mo_447372
