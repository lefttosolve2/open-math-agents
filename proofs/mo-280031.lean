import OMAStatements.S_mo_280031
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n a A B hB x hx
  have hlin : |∑ i, a i * x i| ≤ B * ∑ i, |a i| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul, mul_comm B]
    gcongr
    exact hx i
  have hquad : |∑ i, ∑ j, A i j * x i * x j| ≤ B ^ 2 * ∑ i, ∑ j, |A i j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_assoc, abs_mul, abs_mul, mul_comm (B ^ 2), pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hx i) (hx j) (abs_nonneg _) hB) (abs_nonneg _)
  exact ⟨⟨fun h => h.symm ▸ dvd_zero _, fun h => Int.eq_zero_of_abs_lt_dvd h (by omega)⟩,
    ⟨fun h => h.symm ▸ dvd_zero _, fun h => Int.eq_zero_of_abs_lt_dvd h (by omega)⟩⟩
