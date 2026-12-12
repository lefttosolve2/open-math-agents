import OMAStatements.S_mse_1512443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1512443.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e, pow_mul, show (9 : ℕ) ^ 2 = 81 by norm_num]
  clear hn e
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h : 4 ^ (k + 1 + 1) + 10 * 81 ^ (k + 1) = 4 * (4 ^ (k + 1) + 10 * 81 ^ k) + 7 * (110 * 81 ^ k) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_mul_right 7 _)
