import Mathlib

/-!
# Distribution of random hyperplanes in projective spaces

Source: https://mathoverflow.net/questions/298331
Credit: @treybeathard-jpg

For the source's ambient projective space ℂP^{N−1}, take n = N−2. On the affine
chart with first homogeneous coordinate 1, the remaining coordinates are (x,y).
For a smooth nondegenerate irreducible projective variety X, let ν be the pushforward
of the product of N−1 copies of its smooth sampling probability by the following map:
choose measurable homogeneous representatives of the sampled points, take the signed
cofactor vector of the resulting matrix of rows, and divide by its Hermitian norm.
Successive samples are independent of the previous span almost surely. Any completion
of this map on the null set of dependent rows gives the same hyperplane law. Phases
of the normalized coefficients do not affect either the potential or the current.
The displayed formula computes the transverse current component for any such ν in the
affine chart. Unitary changes of the affine coordinate directions and polarization
recover all components. The homogeneous potential is obtained by subtracting the
logarithm of the norm of the affine homogeneous lift.

The specialization takes two independent points on the smooth conic parameterized by
[1 : a : a^2] with standard projective area probability on the parameter sphere.
The law is concentrated on hyperplanes spanned by the two sampled points. The event
of equal samples has measure zero and the formulas extend there by the tangent line.
-/

namespace OMA.S_mo_298331

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable section

/-- Coefficients of the affine expression a + sum_i b_i x_i + c y. -/
abbrev AffineForm (n : ℕ) := ℂ × (Fin n → ℂ) × ℂ

abbrev Chart (n : ℕ) := (Fin n → ℂ) × ℂ

def normSqForm {n : ℕ} (L : AffineForm n) : ℝ :=
  ‖L.1‖ ^ 2 + (∑ i, ‖L.2.1 i‖ ^ 2) + ‖L.2.2‖ ^ 2

def evaluate {n : ℕ} (L : AffineForm n) (z : Chart n) : ℂ :=
  L.1 + (∑ i, L.2.1 i * z.1 i) + L.2.2 * z.2

/-- The affine logarithmic potential obtained by averaging normalized forms.
Lean uses zero for log 0 and for a nonintegrable Bochner integral. By local joint
integrability of the logarithm and Fubini, these conventions influence the formula
only on a chart-null set for a probability law of normalized forms. -/
def logPotential {n : ℕ} (ν : Measure (AffineForm n)) (z : Chart n) : ℝ :=
  ∫ L, Real.log ‖evaluate L z‖ ∂ν

def verticalLaplacian {n : ℕ} (φ : Chart n → ℝ) (z : Chart n) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ))) 0 +
  iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * Complex.I)) 0

/-- A vertical coefficient of the average current of integration on the hyperplanes.
A form independent of y contributes zero to this component. -/
def normalAction {n : ℕ} (ν : Measure (AffineForm n)) (φ : Chart n → ℝ) : ℝ :=
  ∫ L, if L.2.2 = 0 then 0 else
    ∫ x : Fin n → ℂ, φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) ∂volume ∂ν

/-- Density in the affine parameter a of standard area probability on the Riemann sphere. -/
def parameterDensity (a : ℂ) : ℝ := 1 / (Real.pi * (1 + ‖a‖ ^ 2) ^ 2)

def parameterLaw : Measure ℂ := volume.withDensity (ENNReal.ofReal ∘ parameterDensity)

/-- The line through [1 : a : a²] and [1 : b : b²] has equation y - (a+b)x + ab = 0. -/
def secantForm (p : ℂ × ℂ) : AffineForm 1 :=
  let a := p.1
  let b := p.2
  let r : ℂ := Real.sqrt (‖a*b‖ ^ 2 + ‖a+b‖ ^ 2 + 1)
  (a*b/r, (fun _ => -(a+b)/r), 1/r)

def secantLaw : Measure (AffineForm 1) :=
  Measure.map secantForm (parameterLaw.prod parameterLaw)

/-- The flattened chart (z,w) is related to (x,y) by x=z, y=w+z².
Here the sample contains z and two independent conic parameters. -/
def flattenedSample (p : ℂ × ℂ × ℂ) : ℂ × ℂ :=
  (p.1, -(p.2.1 - p.1) * (p.2.2 - p.1))

def spaceAndSamples : Measure (ℂ × ℂ × ℂ) :=
  volume.prod (parameterLaw.prod parameterLaw)

/-- The coefficient measures of the secant current in the normal and tangent directions.
The tangent coefficient uses the square of the derivative of the flattened graph in z. -/
def conicNormalMeasure : Measure (ℂ × ℂ) :=
  Measure.map flattenedSample spaceAndSamples

def conicTangentMeasure : Measure (ℂ × ℂ) :=
  Measure.map flattenedSample
    (spaceAndSamples.withDensity (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2))

def normalIntegrand (z w u : ℂ) : ℝ :=
  parameterDensity (z + u) * parameterDensity (z - w/u) / ‖u‖ ^ 2

def conicNormalDensity (z w : ℂ) : ℝ := ∫ u : ℂ, normalIntegrand z w u

/-- The density is used off w=0, where the product change of variables is regular.
Its punctured limit defines the tangent trace on the conic, agreeing with the
expected divisor obtained by restricting the logarithmic potential. -/
def conicTangentDensity (z w : ℂ) : ℝ :=
  ∫ u : ℂ, ‖u - w/u‖ ^ 2 * normalIntegrand z w u

theorem main :
    (∀ (n : ℕ) (ν : Measure (AffineForm n)) [IsProbabilityMeasure ν],
      (∀ᵐ L ∂ν, normSqForm L = 1) →
      LocallyIntegrable (logPotential ν) volume ∧
      ∀ (φ : Chart n → ℝ), ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
        normalAction ν φ =
          (2 * Real.pi)⁻¹ * ∫ z, logPotential ν z * verticalLaplacian φ z) ∧
    IsProbabilityMeasure parameterLaw ∧
    (∀ φ : Chart 1 → ℝ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
      normalAction secantLaw φ =
        ∫ p, φ ((fun _ => p.1), p.2 + p.1 ^ 2) ∂conicNormalMeasure) ∧
    conicNormalMeasure = volume.withDensity (fun p => ENNReal.ofReal (conicNormalDensity p.1 p.2)) ∧
    conicTangentMeasure = volume.withDensity (fun p => ENNReal.ofReal (conicTangentDensity p.1 p.2)) ∧
    (∀ z : ℂ, ∃ C > 0, ∃ δ > 0, ∀ z' w : ℂ, ‖z' - z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      |conicNormalDensity z' w - 2 * Real.pi * (parameterDensity z') ^ 2 *
        Real.log (1 / ‖w‖)| ≤ C) ∧
    (∀ z : ℂ, Tendsto (conicTangentDensity z) (𝓝[≠] (0 : ℂ)) (𝓝 (2 * parameterDensity z))) := by
  sorry

end

end OMA.S_mo_298331
