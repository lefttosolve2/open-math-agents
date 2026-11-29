import OMAStatements.S_oeis_a247000
import Mathlib

/-!
# A247000: maximal number of palindromes in a circular binary word of length n: the conjectured package is inconsistent

The coefficient of `X ^ 7` in the generating-function identity contradicts the claimed
recurrence at `n = 7` directly, so the conjunction of the claims is false, whatever the
sequence is.
-/

open OMA.S_oeis_a247000 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247000.main) := by
  rintro ⟨hX, hgf⟩
  -- from here on the sequence is an arbitrary function `f`
  generalize a = f at hgf hX
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * (((X - 1) ^ 2 * (X ^ 2 + X + 1))) =
      C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-1 : ℤ) * (S * X ^ 3) + C (1 : ℤ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((X * (X ^ 13 - X ^ 12 + X ^ 11 - X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 + X ^ 3 + 2 * X ^ 2 + X + 1) : PowerSeries ℤ)) : PowerSeries ℤ) =
      (X ^ 1 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 11 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 12 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 13 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 14 : PowerSeries ℤ) * C (1 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (PowerSeries.coeff 7) hgf
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
  have hr := hX 7 (by norm_num)
  norm_num at h hr
  linarith
