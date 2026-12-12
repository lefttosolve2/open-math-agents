import Mathlib

/-!
# Distribution of the stochastic Fourier multiplier

Source: https://mathoverflow.net/questions/479441/
Barashkov and Gubinelli, https://arxiv.org/abs/1805.10814, §2, equations (4)–(5).
Credit: @treybeathard-jpg

Use a real orthonormal Fourier basis (constant, cosines and sines) on the
torus. The countable index i has frequency radius r i = |n|. In this basis
the free field law is a product of centered normals of variance 1/(1+r²).
The noise input is precisely the deterministic Wiener integral law against
independent standard Brownian motions, for continuous integrands. This law
follows from independent Gaussian increments on step functions and the
Itô isometry by L² approximation. It is taken as a hypothesis here.

The claim with the literal cutoff ρ(|n|/t) fails on the constant mode
already, regardless of the shape of ρ. For the corrected identity we
require nonincrease on nonnegative arguments so that σ is real. We use
C¹ cutoffs with bounded support on the positive ray, which includes smooth
cutoffs. Extending by the limiting value at time zero leaves the integrals
unchanged. We prove the corrected equality on the whole coefficient space,
and equality as written exactly when the zero mode is absent.
-/

namespace OMA.S_mo_479441
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ContDiff Topology
noncomputable section

variable {ι Ω : Type} [MeasurableSpace Ω]

/-- The standard independent deterministic Wiener integral law on [0,t]. -/
def WienerLaw (P : Measure Ω) (W : ι → (ℝ → ℝ) → Ω → ℝ) (t : ℝ) : Prop :=
  ∀ f : ι → ℝ → ℝ, (∀ i, Continuous (f i)) →
    iIndepFun (fun i => W i (f i)) P ∧
    ∀ i, HasLaw (W i (f i))
      (gaussianReal 0 (Real.toNNReal (∫ s in (0:ℝ)..t, f i s ^ 2))) P

def cut (ρ : ℝ → ℝ) (r s : ℝ) : ℝ :=
  if r = 0 then ρ 0 else if s ≤ 0 then 0 else ρ (r / s)

def symbol (ρ : ℝ → ℝ) (r s : ℝ) : ℝ :=
  Real.sqrt (2 * deriv (cut ρ r) s * cut ρ r s) / Real.sqrt (1 + r ^ 2)

def field (r : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun i => gaussianReal 0 (Real.toNNReal (1 / (1 + r i ^ 2))))

def multiplier (a : ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ := a i * z i

def integralField (W : ι → (ℝ → ℝ) → Ω → ℝ) (ρ : ℝ → ℝ) (r : ι → ℝ)
    (ξ : Ω) (i : ι) : ℝ := W i (symbol ρ (r i)) ξ

theorem main :
    ∀ {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ι → (ℝ → ℝ) → Ω → ℝ) (t : ℝ), 0 < t → WienerLaw P W t →
    ∀ (ρ : ℝ → ℝ), ρ 0 = 1 → ∀ (r : ι → ℝ), (∀ i, 0 ≤ r i) →
      (∀ i, r i = 0 →
        P.map (fun ξ => integralField W ρ r ξ i) = Measure.dirac 0 ∧
        ((field r).map (multiplier fun j => ρ (r j / t))).map (fun z => z i) =
          gaussianReal 0 1) ∧
      (ContDiff ℝ 1 ρ → (∀ x ≥ 0, 0 ≤ ρ x) → AntitoneOn ρ (Ici 0) →
        (∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ρ x = 0) →
          P.map (integralField W ρ r) =
            (field r).map (multiplier fun i => if r i = 0 then 0 else ρ (r i / t)) ∧
          (P.map (integralField W ρ r) =
            (field r).map (multiplier fun i => ρ (r i / t)) ↔ ∀ i, r i ≠ 0)) := by
  sorry

end
end OMA.S_mo_479441
