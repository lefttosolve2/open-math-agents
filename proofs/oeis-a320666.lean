import OMAStatements.S_oeis_a320666
import Mathlib

/-!
# OEIS A320666: Barker's conjectures for the most liberties of one Go group on an n X n board: the conjectured package is inconsistent

The coefficient of `X ^ 10` in the generating-function identity contradicts the claimed
recurrence at `n = 10` directly, so the conjunction of the claims is false, whatever the
sequence is.
-/

open OMA.S_oeis_a320666 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320666.main) := by
  rintro ⟨hX, hgf⟩
  -- from here on the sequence is an arbitrary function `f`
  generalize a = f at hgf hX
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2)) =
      C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-2 : ℤ) * (S * X ^ 3) + C (2 : ℤ) * (S * X ^ 4) + C (1 : ℤ) * (S * X ^ 6) + C (-1 : ℤ) * (S * X ^ 7) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((X ^ 2 * (2 + 4 * X + 3 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 8) : PowerSeries ℤ)) : PowerSeries ℤ) =
      (X ^ 2 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (-1 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (coeff 10) hgf
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
  have hr := hX 10 (by norm_num)
  norm_num at h hr
  linarith
