import OMAStatements.S_mse_2759636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2759636.main := by
  intro n
  obtain ⟨k, hk⟩ := Nat.succ_dvd_centralBinom n
  have hc : (2 * n).choose n = (n + 1) * k := by rw [← Nat.centralBinom_eq_two_mul_choose]; exact hk
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc; omega)
  refine ⟨k, hk0, ?_⟩
  rw [hc]
  push_cast
  field_simp
