import Mathlib

/-!
# The Picard condition for the circle Bessel kernel

Didier Felbacq identifies the Picard condition in his answer to
MathOverflow question 463843. We use the Fourier diagonalization displayed in the question.
https://mathoverflow.net/questions/463843

With normalized Fourier coefficients on the circle of period 2π, the
integral against angular Lebesgue measure has multiplier 2π Jₙ(1)².
The squared multiplier uses the nonnegative order |n| since changing the
sign of an integer Bessel order changes at most the sign of the value.
-/

namespace OMA.S_mo_463843

open MeasureTheory
open scoped ENNReal

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable abbrev AngularL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

noncomputable def multiplier (n : ℤ) : ℂ :=
  let J : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + n.natAbs) /
    ((k.factorial : ℝ) * ((k + n.natAbs).factorial : ℝ))
  ((2 * Real.pi * J ^ 2 : ℝ) : ℂ)

noncomputable def coeff (f : AngularL2) (n : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi) f n

theorem main : ∀ f : AngularL2,
    (∃ σ : AngularL2, ∀ n : ℤ, multiplier n * coeff σ n = coeff f n) ↔
      (∀ n : ℤ, multiplier n = 0 → coeff f n = 0) ∧
        Summable (fun n : ℤ => ‖coeff f n / multiplier n‖ ^ 2) := by
  sorry

end OMA.S_mo_463843
