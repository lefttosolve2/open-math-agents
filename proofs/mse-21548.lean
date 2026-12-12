import OMAStatements.S_mse_21548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_21548.main := by
  intro n
  have hm : (3 * n ^ 5 + 5 * n ^ 3 + 7 * n) % 15 = (3 * (n % 15) ^ 5 + 5 * (n % 15) ^ 3 + 7 * (n % 15)) % 15 :=
    ((((Int.mod_modEq n 15).symm.pow 5).mul_left 3).add (((Int.mod_modEq n 15).symm.pow 3).mul_left 5)).add
      ((Int.mod_modEq n 15).symm.mul_left 7)
  have h0 := Int.emod_nonneg n (by norm_num : (15 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 15)
  have hd : (15 : ℤ) ∣ 3 * n ^ 5 + 5 * n ^ 3 + 7 * n := by
    rw [Int.dvd_iff_emod_eq_zero, hm]
    generalize n % 15 = r at h0 h1 ⊢
    interval_cases r <;> first | omega | norm_num
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  have hq : ((3 * n ^ 5 + 5 * n ^ 3 + 7 * n : ℤ) : ℚ) = ((15 * k : ℤ) : ℚ) := by rw [hk]
  push_cast at hq
  linear_combination hq / 15
