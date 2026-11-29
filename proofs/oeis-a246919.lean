import OMAStatements.S_oeis_a246919
import Mathlib

/-!
# A246919: longest nontrivial integral cevian of an equilateral triangle of side n: the conjectured package is inconsistent

The denominator is `(1 - X ^ 4) ^ 3`, so the coefficient of `X ^ 16` in the
generating-function identity reads `a 16 - 3 a 12 + 3 a 8 - a 4 = 4`, while the claimed
recurrence at `n = 16` says the same combination is `0`. So the two claims contradict
each other, whatever the sequence is.
-/

open OMA.S_oeis_a246919 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246919.main) := by
  rintro ⟨hX, hgf⟩
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3)) =
      C (1 : ℤ) * (S * X ^ 0) + C (-3 : ℤ) * (S * X ^ 4) + C (3 : ℤ) * (S * X ^ 8) + C (-1 : ℤ) * (S * X ^ 12) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((X ^ 3 * (7 + 19 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 + X ^ 8 - 11 * X ^ 9 + X ^ 10 + 2 * X ^ 11 + 4 * X ^ 13) : PowerSeries ℤ)) : PowerSeries ℤ) =
      (X ^ 3 : PowerSeries ℤ) * C (7 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (19 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (14 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (16 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (13 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (-4 : ℤ) + (X ^ 11 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 12 : PowerSeries ℤ) * C (-11 : ℤ) + (X ^ 13 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 14 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 16 : PowerSeries ℤ) * C (4 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (coeff 16) hgf
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
  have hr := hX 16 (by norm_num)
  norm_num at h hr
  linarith
