import Mathlib

/-!
# The power spectrum of a quasiperiodic signal

A continuous function on a finite-dimensional torus is sampled along a
linear flow with rationally independent angular frequencies. The torus
has unit periods here, so the angular coordinates are divided by 2π.
The observation starts at the origin. A change of initial phase is
absorbed by translating the continuous function.

We identify a finite positive measure whose inverse Fourier transform
is the long-time autocorrelation. Its atoms occur at integer combinations
of the original frequencies and have masses equal to the squared norms
of the corresponding Fourier coefficients. The total mass is the
mean-square amplitude on the torus with normalized Haar measure. Some
integer combinations can have weight zero. The allowed frequencies may
be dense even though the measure is entirely atomic.

The time average against each frequency recovers its complex Fourier
coefficient, with value zero off the integer span. At any frequency with
nonzero coefficient the proposed pointwise periodogram grows without
bound. The power in an individual spectral line is finite. The proof
uses uniform approximation by trigonometric polynomials and Parseval.

Original question by Mark
https://mathoverflow.net/questions/220463/
Mathlib's torus Fourier theory
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircleMulti.lean
-/

open MeasureTheory Set Filter Real Complex UnitAddTorus AddCircle
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace OMA.S_mo_220463

local instance circleHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section
def tone (v t : ℝ) := Complex.exp (((v*t:ℝ):ℂ)*Complex.I)

def flow {d : Type*} (ω : d → ℝ) (t : ℝ) : UnitAddTorus d :=
  fun i => ((ω i*t/(2*Real.pi):ℝ) : UnitAddCircle)

def frequency {d : Type*} [Fintype d] (ω : d → ℝ) (k : d → ℤ) := ∑ i, (k i : ℝ)*ω i

def average (g : ℝ → ℂ) (T : ℝ) : ℂ := (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, g t
end

section
def sample {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν t : ℝ) :=
  f (flow ω t)*tone (-ν) t

def bohr {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν : ℝ) :=
  average (sample ω f ν)
end

section
def power {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) : Measure ℝ :=
  Measure.sum fun k : d → ℤ => ENNReal.ofReal (‖mFourierCoeff f k‖^2) • Measure.dirac (frequency ω k)
end

section
variable {d : Type*} [Fintype d]

def periodogram (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν T : ℝ) : ℝ :=
  ‖∫ t in (0:ℝ)..T, sample ω f ν t‖^2/T
end

section
theorem main :
    ∀ {d : Type} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)),
    (∀ k ≠ 0, frequency ω k ≠ 0) →
    (∀ s, Tendsto (average (fun t => conj (f (flow ω t)) * f (flow ω (t+s)))) atTop
      (𝓝 (∫ ν, tone ν s ∂power ω f))) ∧
    (power ω f univ = ENNReal.ofReal (∫ x, ‖f x‖^2)) ∧
    (power ω f (range (frequency ω))ᶜ = 0) ∧
    (∀ k, power ω f {frequency ω k} = ENNReal.ofReal (‖mFourierCoeff f k‖^2)) ∧
    (∀ k, Tendsto (bohr ω f (frequency ω k)) atTop (𝓝 (mFourierCoeff f k))) ∧
    (∀ ν ∉ range (frequency ω), Tendsto (bohr ω f ν) atTop (𝓝 0)) ∧
    (∀ k, mFourierCoeff f k ≠ 0 → Tendsto (periodogram ω f (frequency ω k)) atTop atTop) := by
  sorry
end

end OMA.S_mo_220463
