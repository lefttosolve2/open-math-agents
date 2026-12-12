import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A probabilistic Mellin model for Dedekind zeta functions

Source: user5831, https://mathoverflow.net/questions/67506
Credit: @siddsg7

Use one weight w = 1/2 per real place and w = 1 per complex place.
For any tilt b > 1 the first factor is sampled from a positive theta
density. The series is over ideal norms with their multiplicities and
is Gaussian in the norm if the chosen place is real. The remaining
independent factors are standard gamma draws of shapes b*w.
Raise each draw to its weight and multiply them together with the
discriminant and pi scale. The nested integral gives the expectation
under these independent draws. Its Mellin moments are exactly
Λ_K(b+s)/Λ_K(b) for every real b+s > 1. Multiplying the completion by a
constant independent of s does not change the ratio.

This uses the unfolded Mellin method and needs no random walk limit.
The tilt matters. For any positive random variable, a finite half
moment cannot vanish. Hence an unshifted moment formula for the
pole-removed completion cannot extend to fields with a central zero.
Such fields are known by Armitage and Fröhlich, see the introduction of
https://doi.org/10.1007/s00222-025-01373-6. The existence of these fields
is background only and is not used in the positive construction.
-/
namespace OMA.S_mo_67506

open NumberField NumberField.InfinitePlace MeasureTheory Set
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

def count (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n+1}

def Z (s : ℝ) : ℝ := (NumberField.dedekindZeta K s).re

def theta (w t : ℝ) : ℝ :=
  ∑' n : ℕ, count K n * Real.exp (-(((n+1 : ℕ) : ℝ) ^ w⁻¹ * t))

def weights : List ℝ :=
  List.replicate (nrRealPlaces K) (1/2) ++ List.replicate (nrComplexPlaces K) 1

def scale : ℝ :=
  Real.sqrt |(discr K : ℝ)| / ((Real.sqrt Real.pi) ^ nrRealPlaces K *
    (2 * Real.pi) ^ nrComplexPlaces K)

def arch (ws : List ℝ) (s : ℝ) := (ws.map (fun w => Real.Gamma (w*s))).prod

def completed (s : ℝ) := (scale K)^s * arch (weights K) s * Z K s

def density (w b t : ℝ) :=
  t^(w*b-1) * theta K w t / (Real.Gamma (w*b) * Z K b)

def gammaPDF (w b t : ℝ) := t^(w*b-1) * Real.exp (-t) / Real.Gamma (w*b)

def gammaDraws (b : ℝ) (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => f x
  | w :: ws, x =>
    ∫ t in Ioi (0:ℝ), gammaPDF w b t * gammaDraws b f ws (x * t^w)

def expectation (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  match weights K with
  | [] => 0
  | w :: ws =>
    ∫ t in Ioi (0:ℝ), density K w b t * gammaDraws b f ws (scale K * t^w)

def Model : Prop :=
  (∀ s : ℝ, 1 < s → (Z K s : ℂ) = dedekindZeta K s) ∧
  (∀ w t : ℝ, 0 < w → 0 < t → HasSum
    (fun n : ℕ => count K n * Real.exp (-(((n+1 : ℕ) : ℝ) ^ w⁻¹ * t))) (theta K w t)) ∧
  (∀ w s : ℝ, 0 < w → 1 < s →
    (∫ t in Ioi (0:ℝ), t^(w*s-1) * theta K w t) = Real.Gamma (w*s) * Z K s) ∧
  (∀ w b : ℝ, 0 < w → 1 < b →
    (∀ t : ℝ, 0 < t → 0 ≤ density K w b t ∧ 0 ≤ gammaPDF w b t) ∧
    (∫ t in Ioi (0:ℝ), density K w b t) = 1 ∧
    (∫ t in Ioi (0:ℝ), gammaPDF w b t) = 1) ∧
  (∀ b : ℝ, 1 < b → 0 < completed K b ∧ expectation K b (fun _ => 1) = 1 ∧
    ∀ s : ℝ, 1 < b+s →
      expectation K b (fun x => x^s) = completed K (b+s) / completed K b)

def Claim : Prop :=
  (∀ (K : Type) [Field K] [NumberField K], Model K) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ), (∀ᵐ x ∂μ, 0 < X x) → Integrable (fun x => X x ^ (1/2 : ℝ)) μ →
    (∫ x, X x ^ (1/2 : ℝ) ∂μ) ≠ 0)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_67506
