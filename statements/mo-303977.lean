import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Distance to the Gaussian family and Boltzmann entropy production
Source: https://mathoverflow.net/questions/303977
The variational identity is for arbitrary dimension and finite second moment.
The second assertion makes precise a limitation on the requested relation:
even for the usual elastic, isotropically scattering Maxwell kernel, the
entropy production can differ for two densities at the very same distance
from the Gaussian family. The squared distance suffices for this comparison.
-/
namespace OMA.S_mo_303977
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Coupling {n : ℕ} (μ ν : Measure (Space n)) (π : Measure (Space n × Space n)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

def GaussianDensityLaw {n : ℕ} (ν : Measure (Space n)) : Prop :=
  ∃ (b : Space n) (A : Space n ≃L[ℝ] Space n),
    ν = (stdGaussian (Space n)).map (fun z => b + A z)

noncomputable def distanceSquared {n : ℕ} (μ : Measure (Space n)) : ℝ :=
  sInf {s | ∃ ν, GaussianDensityLaw ν ∧ ∃ π, Coupling μ ν π ∧
    s = ∫ q, ‖q.1 - q.2‖^2 ∂π}

noncomputable def correlationSquared {n : ℕ} (m : Space n)
    (π : Measure (Space n × Space n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (∫ q, (q.1 i - m i) * q.2 j ∂π)^2

noncomputable def densityLaw (f : Space 2 → ℝ) : Measure (Space 2) :=
  volume.withDensity (fun v => ENNReal.ofReal (f v))

/-- The direction of a standard Gaussian gives uniform angular scattering.
The omitted positive normalization constant is the same for both densities. -/
noncomputable def production (f : Space 2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ w, ∫⁻ z,
    let center : Space 2 := (1/2 : ℝ) • (v + w)
    let offset := (‖v-w‖ / (2*‖z‖)) • z
    let a := f v * f w
    let b := f (center+offset) * f (center-offset)
    ENNReal.ofReal ((a-b) * (Real.log a - Real.log b)) ∂stdGaussian (Space 2) ∂volume ∂volume

theorem main :
    (∀ (n : ℕ) (μ : Measure (Space n)), IsProbabilityMeasure μ →
      MemLp (id : Space n → Space n) 2 μ →
      let m := ∫ x, x ∂μ
      distanceSquared μ = (∫ x, ‖x-m‖^2 ∂μ) -
        sSup {t | ∃ π, Coupling μ (stdGaussian (Space n)) π ∧ t = correlationSquared m π}) ∧
    (∃ f g : Space 2 → ℝ, Continuous f ∧ Continuous g ∧
      (∀ x, 0 < f x ∧ 0 < g x) ∧ GaussianDensityLaw (densityLaw f) ∧
      GaussianDensityLaw (densityLaw g) ∧ distanceSquared (densityLaw f) = 0 ∧
      distanceSquared (densityLaw g) = 0 ∧ production f = 0 ∧ 0 < production g) := by
  sorry

end OMA.S_mo_303977
