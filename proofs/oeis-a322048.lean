import OMAStatements.S_oeis_a322048
import Mathlib

open OMA.S_oeis_a322048
open PowerSeries

theorem S8_rec (m : ℕ) : a (m + 6) - a (m + 5) - a (m + 5) - a (m + 5) + a (m + 4) + a (m + 4) = 0 := by
  simp only [a]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a322048.main := by
  have hL : (PowerSeries.mk a * ((1 - X) * (1 - 2 * X)) : PowerSeries ℤ) =
      PowerSeries.mk a - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 1 -
        PowerSeries.mk a * X ^ 1 + PowerSeries.mk a * X ^ 2 + PowerSeries.mk a * X ^ 2 := by
    ring
  have hR : (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) =
      X ^ 1 + C (2 : ℤ) * X ^ 2 + C (2 : ℤ) * X ^ 3 + C (6 : ℤ) * X ^ 5 := by
    (try simp only [map_ofNat, map_one, map_neg, one_mul, pow_one]) <;> ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk,
    coeff_C_mul_X_pow, coeff_X_pow, coeff_one, coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · norm_num [a]
  · norm_num [a]
  · norm_num [a]
  · norm_num [a]
  · norm_num [a]
  · norm_num [a]
  · have := S8_rec n
    simp only [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by omega,
      show n + 6 - 1 = n + 5 by omega, show n + 6 - 2 = n + 4 by omega]
    split_ifs <;> first | contradiction | omega | linarith
