import OMAStatements.S_oeis_a230370
import Mathlib

open OMA.S_oeis_a230370
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a230370.main := by
  have h2 : ∀ j, d2 (j + 4) + d2 (j + 5) - d2 (j + 6) - d2 (j + 7) = 0 := by
    intro j; unfold d2; split_ifs <;> omega
  have key : ∀ j, a (j + 12) - a (j + 11) - 2 * a (j + 10) + 2 * a (j + 9) + a (j + 8) - a (j + 7) = 0 := by
    intro j
    have e12 : a (j + 12) = prog (j + 13) := by simp [a]
    have e11 : a (j + 11) = prog (j + 12) := by simp [a]
    have e10 : a (j + 10) = prog (j + 11) := by simp [a]
    have e9 : a (j + 9) = prog (j + 10) := by simp [a]
    have e8 : a (j + 8) = prog (j + 9) := by simp [a]
    have e7 : a (j + 7) = prog (j + 8) := by simp [a]
    have p13 : prog (j + 13) = prog (j + 12) + d1 (j + 13) := rfl
    have p11 : prog (j + 11) = prog (j + 10) + d1 (j + 11) := rfl
    have p9 : prog (j + 9) = prog (j + 8) + d1 (j + 9) := rfl
    have q13 : d1 (j + 13) = d1 (j + 12) + d2 (j + 13) := rfl
    have q12 : d1 (j + 12) = d1 (j + 11) + d2 (j + 12) := rfl
    have q11 : d1 (j + 11) = d1 (j + 10) + d2 (j + 11) := rfl
    have q10 : d1 (j + 10) = d1 (j + 9) + d2 (j + 10) := rfl
    have r := h2 (j + 6)
    simp only [show j + 6 + 4 = j + 10 from rfl, show j + 6 + 5 = j + 11 from rfl,
      show j + 6 + 6 = j + 12 from rfl, show j + 6 + 7 = j + 13 from rfl] at r
    rw [e12, e11, e10, e9, e8, e7]
    linarith
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 - X ^ 2) ^ 2) = F - (F * X ^ 1) - C (2 : ℤ) * (F * X ^ 2) + C (2 : ℤ) * (F * X ^ 3) + (F * X ^ 4) - (F * X ^ 5) := by
    intro F; simp only [map_ofNat, map_one, pow_one]; ring
  have hr : (X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 + 9 * X ^ 4 + X ^ 2 + 3 * X + 3) : PowerSeries ℤ) = C (3 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 + X ^ 5 + C (9 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 - C (21 : ℤ) * X ^ 9 - C (5 : ℤ) * X ^ 10 + C (11 : ℤ) * X ^ 11 := by
    simp only [map_ofNat, map_one, pow_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C_mul_X_pow, coeff_X_pow, coeff_one, coeff_C]
  by_cases hn : n < 12
  · interval_cases n <;> norm_num [a, prog, d1, d2]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega]
    simp only [sub_zero, add_zero, zero_add, mul_zero]; linarith [key m]
