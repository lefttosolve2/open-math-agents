import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Log Sobolev inequality for Wiener space

Source: https://mathoverflow.net/questions/392118

The question asks for the Malliavin energy of the square root of a stochastic
exponential under Novikov's condition. The theorem gives a negative answer
to its existence as a finite Malliavin energy under that condition alone.
It quantifies over Wiener realizations and the general class of progressively
measurable integrands and time horizons. The Brownian natural filtration is
used, with stochastic integrands identified by product almost-everywhere equality.
The Brownian law is specified by continuous paths, starting at zero, and
centered Gaussian increments independent of the past with variance equal to
the elapsed time. The zero-variance increment has the point mass at zero.

The Itô integral is described by its $L^2$ graph, using adapted step
processes. Under Novikov's condition the integrand is square integrable
against time times Wiener measure, so the $L^2$ construction applies.
The Malliavin Sobolev condition is given by Gaussian integration by parts
against cylinder tests. The directions are $t \mapsto \min(s,t)$ for
$s \in [0,T]$. Their derivatives span a dense subspace of the
Cameron-Martin space. The weak derivative is required to belong to
$L^2$ of Wiener measure times time measure. For a density $Z$, this
condition on $\sqrt{Z}$ is the finite-energy condition for the
right-hand side in the question.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_392118

variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def normalDensity (v : ℝ≥0) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))

noncomputable def centeredNormal (v : ℝ≥0) : Measure ℝ :=
  if v = 0 then Measure.dirac 0
  else volume.withDensity (fun x ↦ ENNReal.ofReal (normalDensity v x))

/-- A real Brownian motion given by its path properties and Gaussian independent increments. -/
structure IsWienerProcess (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  continuousPaths : ∀ᵐ ω ∂P, Continuous (B · ω)
  startsAtZero : ∀ᵐ ω ∂P, B 0 ω = 0
  incrementLaw : ∀ s t, s ≤ t →
    MeasurePreserving (fun ω ↦ B t ω - B s ω) P (centeredNormal (t - s))
  incrementIndependent : ∀ s t, s ≤ t →
    IndepFun (fun ω (u : Iic s) ↦ B u ω) (fun ω ↦ B t ω - B s ω) P

noncomputable def timeMeasure (T : ℝ≥0) : Measure ℝ :=
  volume.restrict (Ioc 0 (T : ℝ))

/-- The natural sigma-algebra up to time `t`. -/
abbrev history (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : Iic t) ↦ B u ω) inferInstance

def ProgressivelyMeasurable (B φ : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t, Measurable[Subtype.instMeasurableSpace.prod (history B t)]
    (fun p : Iic t × Ω ↦ φ p.1 p.2)

def AdmissibleStep (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (t : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) : Prop :=
  t 0 = 0 ∧ t n = T ∧ StrictMonoOn t (Iic n) ∧
    ∀ i < n, Measurable[history B (t i)] (a i) ∧ MemLp (a i) 2 P

noncomputable def stepProcess (n : ℕ) (t : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, if t i < s ∧ s ≤ t (i + 1) then a i ω else 0

noncomputable def stepIntegral (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, a i ω * (B (t (i + 1)) ω - B (t i) ω)

def IsItoIntegral (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (φ : ℝ≥0 → Ω → ℝ) (J : Ω → ℝ) : Prop :=
  MemLp J 2 P ∧
    ∃ (n : ℕ → ℕ) (t : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ j, AdmissibleStep P B T (n j) (t j) (a j)) ∧
      Tendsto (fun j ↦ ∫⁻ z, ENNReal.ofReal
        ((stepProcess (n j) (t j) (a j) z.1.toNNReal z.2 - φ z.1.toNNReal z.2) ^ 2)
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫⁻ ω, ENNReal.ofReal
        ((stepIntegral B (n j) (t j) (a j) ω - J ω) ^ 2) ∂P) atTop (𝓝 0)

noncomputable def energy (T : ℝ≥0) (φ : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ u, (φ u.toNNReal ω) ^ 2 ∂timeMeasure T

def Novikov (P : Measure Ω) (T : ℝ≥0) (φ : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Integrable (fun u ↦ (φ u.toNNReal ω) ^ 2) (timeMeasure T)) ∧
    Integrable (fun ω ↦ Real.exp (energy T φ ω / 2)) P

noncomputable def rootExponential (T : ℝ≥0) (φ : ℝ≥0 → Ω → ℝ) (J : Ω → ℝ)
    (ω : Ω) : ℝ :=
  Real.exp ((J ω - energy T φ ω / 2) / 2)

def cylinder {m : ℕ} (B : ℝ≥0 → Ω → ℝ) (t : Fin m → ℝ≥0)
    (ψ : (Fin m → ℝ) → ℝ) (ω : Ω) : ℝ :=
  ψ (fun i ↦ B (t i) ω)

noncomputable def divergence {m : ℕ} (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (t : Fin m → ℝ≥0) (ψ : (Fin m → ℝ) → ℝ) (ω : Ω) : ℝ :=
  B s ω * cylinder B t ψ ω -
    deriv (fun x : ℝ ↦ ψ (fun i ↦ B (t i) ω + x * (min s (t i) : ℝ))) 0

noncomputable def direction (T s : ℝ≥0) (G : Ω × ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Iic (s : ℝ), G (ω, u) ∂timeMeasure T

def HasFiniteMalliavinEnergy (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (F : Ω → ℝ) : Prop :=
  MemLp F 2 P ∧
    ∃ G : Ω × ℝ → ℝ, MemLp G 2 (P.prod (timeMeasure T)) ∧
      ∀ s ≤ T, MemLp (direction T s G) 2 P ∧
        ∀ (m : ℕ) (t : Fin m → ℝ≥0), (∀ i, t i ≤ T) →
          ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 ψ →
            MemLp (cylinder B t ψ) 2 P → MemLp (divergence B s t ψ) 2 P →
            (∫ ω, direction T s G ω * cylinder B t ψ ω ∂P) =
              ∫ ω, F ω * divergence B s t ψ ω ∂P

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsWienerProcess P B →
      (∀ t, StronglyMeasurable (B t)) →
        ¬ ∀ (T : ℝ≥0), 0 < T → ∀ (φ : ℝ≥0 → Ω → ℝ) (J : Ω → ℝ),
          ProgressivelyMeasurable B φ →
          Novikov P T φ →
          IsItoIntegral P B T φ J →
          HasFiniteMalliavinEnergy P B T (rootExponential T φ J) := by sorry

end OMA.S_mo_392118
