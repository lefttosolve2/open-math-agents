import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Average scale of the least singular value of shifted Ginibre matrices

Source: https://mathoverflow.net/questions/327817
Author: Dominik, 11 April 2019 (question text CC BY-SA at the source).
Formalization credit: @momiji555 (Codex, gpt-6.1-sol).

The question explicitly allows the average scaling as an alternative to a full
distribution formula. We state that alternative for both real and complex
Ginibre matrices and every fixed complex shift. The source's "of order" and
scaling notation are read as two-sided bounds with positive constants, not an
asymptotic equivalent with leading coefficient exactly one. The constants may
depend on the symmetry class and fixed shift, but not on the dimension.

The transition radius is 1. The missing critical exponent is 3/4, the standard
singular-value cusp scale: see Cipolloni, Erdos, Schroeder, "On the condition
number of the shifted real Ginibre ensemble", arXiv:2105.13719, Section 2.1,
and their "Optimal lower bound on the least singular value of the shifted
Ginibre ensemble", arXiv:1908.01653. These references explain the critical
scale; no proof of the mean bounds is provided in this statement submission.

`complexEntries = false` gives independent real Gaussians of variance 1/n.
For `true`, real and imaginary parts are independent with variance 1/(2n),
so the complex entry has E|entry|^2 = 1/n. The unused imaginary coordinates in
the real case are integrated out of a product probability measure.

Both ensembles are regarded as complex matrices so complex shifts are allowed
also in the real case. For real matrices and real shifts their complex-linear
singular values coincide with the usual real singular values. Mathlib uses
descending, zero-indexed singular values, so index n-1 is the least of the n
singular values. Only positive dimensions occur in the claims below.
-/

namespace OMA.S_mo_327817

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

abbrev Index (n : ℕ) := Fin n × Fin n × Fin 2
abbrev Samples (n : ℕ) := Index n → ℝ

/-- Variance of each sampled real coordinate. -/
noncomputable def coordinateVariance (n : ℕ) (complexEntries : Bool) : ℝ≥0 :=
  ((if complexEntries then 2 else 1) * (n : ℝ≥0))⁻¹

/-- Product Gaussian law: entries and real/imaginary coordinates are independent. -/
noncomputable def sampleLaw (n : ℕ) (complexEntries : Bool) : Measure (Samples n) :=
  Measure.pi (fun _ : Index n => gaussianReal 0 (coordinateVariance n complexEntries))

/-- A real or circular complex Ginibre sample, with the source's normalization. -/
noncomputable def draw (n : ℕ) (complexEntries : Bool) (g : Samples n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (g (i, j, 0) : ℂ) +
    if complexEntries then Complex.I * (g (i, j, 1) : ℂ) else 0

/-- The actual least singular value in the Euclidean (Hilbert) norm. -/
noncomputable def leastSingular (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (n - 1)

noncomputable def shiftedLeast (n : ℕ) (complexEntries : Bool) (z : ℂ)
    (g : Samples n) : ℝ :=
  leastSingular n (draw n complexEntries g + z • (1 : Matrix (Fin n) (Fin n) ℂ))

noncomputable def averageLeast (n : ℕ) (complexEntries : Bool) (z : ℂ) : ℝ :=
  ∫ g : Samples n, shiftedLeast n complexEntries z g ∂sampleLaw n complexEntries

/-- The three regimes proposed in the question, with critical exponent 3/4. -/
noncomputable def scale (n : ℕ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then (n : ℝ)⁻¹ else
    if ‖z‖ = 1 then (n : ℝ) ^ (-(3 : ℝ) / 4) else 1

/-- Mean scaling for all fixed shifts in both symmetry classes. -/
theorem main :
    ∀ (complexEntries : Bool) (z : ℂ),
      (∀ n : ℕ, 0 < n → Integrable (shiftedLeast n complexEntries z)
        (sampleLaw n complexEntries)) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          c * scale n z ≤ averageLeast n complexEntries z ∧
          averageLeast n complexEntries z ≤ C * scale n z := by
  sorry

end OMA.S_mo_327817