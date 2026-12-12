import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fractional Laplacian of the logarithm of the Euclidean norm

Source: https://mathoverflow.net/questions/397681 (Student, 16 July 2021).
Question text: CC BY-SA, attributed at the source URL.
Credit: @momiji555

We use the standard pointwise singular-integral interpretation of
`(-Δ)^(s/2)` (Fourier multiplier `|ξ|^s`, with angular-frequency Fourier
transform), at every nonzero point where the original logarithm is defined.
The arbitrary value `Real.log 0 = 0` does not affect the integrals.
The principal value is taken by deleting a Euclidean ball about the singularity.
Integrability of every truncated integral is included, so that Lean's default
value for a nonintegrable Bochner integral cannot make the statement vacuous.

The explicit coefficient is obtained by differentiating the Riesz power formula
at exponent zero. The power formula and its pole convention are recorded in
Kwaśnicki's answer https://mathoverflow.net/a/361046 and in Theorem 3.1 / Table 1
of his survey, DOI:10.1515/9783110571622-007, which is the reference suggested
in the source comments. We set the coefficient to zero explicitly in the
exceptional case `n = s = 1`, corresponding to the reciprocal-gamma zero.
This states the pointwise formula, not a distributional identity at the origin.
-/

namespace OMA.S_mo_397681

open MeasureTheory Filter
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Positive normalization for the order-s fractional Laplacian. -/
noncomputable def normalization (n : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ s * Real.Gamma (((n : ℝ) + s) / 2) /
    (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s / 2)|)

/-- Translation of the usual singular integral, before deleting its central ball. -/
noncomputable def kernel (n : ℕ) (s : ℝ) (x y : Space n) : ℝ :=
  (Real.log ‖x‖ - Real.log ‖x + y‖) / ‖y‖ ^ ((n : ℝ) + s)

/-- The explicitly evaluated scalar multiplying `|x|^(-s)`. -/
noncomputable def coefficient (n : ℕ) (s : ℝ) : ℝ :=
  if n = 1 ∧ s = 1 then 0 else
    -((2 : ℝ) ^ (s - 1) * Real.Gamma ((n : ℝ) / 2) * Real.Gamma (s / 2) /
      Real.Gamma (((n : ℝ) - s) / 2))

/-- Formula for every dimension and every fractional order in the source's range. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s → s < 2 →
      ∀ (x : Space n), x ≠ 0 →
        (∀ ε : ℝ, 0 < ε →
          IntegrableOn (kernel n s x) {y : Space n | ε < ‖y‖}) ∧
        Tendsto
          (fun ε : ℝ => normalization n s *
            ∫ y in {y : Space n | ε < ‖y‖}, kernel n s x y)
          (𝓝[Set.Ioi 0] 0)
          (𝓝 (coefficient n s * ‖x‖ ^ (-s))) := by
  sorry

end OMA.S_mo_397681