import OMAStatements.S_mse_514018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_514018.main := by
  intro G _ a b h1 h2
  have haa : a * a = 1 := by rw [← pow_two, h2]
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  rw [ha] at h1
  have e1 : MulAut.conj a (b ^ 2) = b ^ 3 := by rw [MulAut.conj_apply, ha, h1]
  have e2 : MulAut.conj a (b ^ 3) = b ^ 2 := by
    rw [MulAut.conj_apply, ← h1, ha,
      show a * (a * b ^ 2 * a) * a = (a * a) * b ^ 2 * (a * a) by simp only [mul_assoc], haa, one_mul, mul_one]
  have e3 : b ^ 9 = b ^ 4 := by
    calc b ^ 9 = (b ^ 3) ^ 3 := by rw [← pow_mul]
      _ = (MulAut.conj a (b ^ 2)) ^ 3 := by rw [e1]
      _ = MulAut.conj a (b ^ 6) := by rw [← map_pow, ← pow_mul]
      _ = MulAut.conj a ((b ^ 3) ^ 2) := by rw [← pow_mul]
      _ = (b ^ 2) ^ 2 := by rw [map_pow, e2]
      _ = b ^ 4 := by rw [← pow_mul]
  have e4 : b ^ 4 * b ^ 5 = b ^ 4 * 1 := by rw [← pow_add, mul_one, ← e3]
  exact mul_left_cancel e4
