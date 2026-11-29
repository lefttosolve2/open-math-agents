import OMAStatements.S_oeis_a210377
import Mathlib

/-!
# A210377: number of 2 X 2 matrices with all terms in {0,1,...,n} and (sum of terms) = n + 5: the conjectured package is inconsistent

The coefficient of `X ^ 7` in the generating-function identity contradicts the claimed
recurrence at `n = 7` directly, so the conjunction of the claims is false, whatever the
sequence is.
-/

open OMA.S_oeis_a210377 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210377.main) := by
  rintro ⟨hgf, -, hX⟩
  -- from here on the sequence is an arbitrary function `f`
  generalize a = f at hgf hX
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 4) =
      C (1 : ℤ) * (S * X ^ 0) + C (-4 : ℤ) * (S * X ^ 1) + C (6 : ℤ) * (S * X ^ 2) + C (-4 : ℤ) * (S * X ^ 3) + C (1 : ℤ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ)) : PowerSeries ℤ) =
      (X ^ 2 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (15 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (-20 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (-4 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (6 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (PowerSeries.coeff 7) hgf
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
  have hr := hX 7 (by norm_num)
  norm_num at h hr
  linarith
