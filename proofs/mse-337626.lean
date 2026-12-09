import OMAStatements.S_mse_337626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_337626.main := by
  intro G _ a b ha2 h
  have ha : a * a = 1 := by rw [← sq]; exact ha2
  have conj : ∀ (c : G) (n : ℕ), (a * c * a) ^ n = a * c ^ n * a := by
    intro c n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, ha]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc a * c ^ k * a * (a * c * a) = a * c ^ k * (a * a) * c * a := by simp only [mul_assoc]
        _ = a * (c ^ k * c) * a := by rw [ha, mul_one]; simp only [mul_assoc]
  have h4 : b ^ 4 = a * b ^ 7 * a := by
    have e : a * (a * b ^ 4 * a) * a = (a * a) * b ^ 4 * (a * a) := by simp only [mul_assoc]
    rw [ha, one_mul, mul_one, h] at e
    exact e.symm
  have key : b ^ 16 = b ^ 49 := by
    calc b ^ 16 = (b ^ 4) ^ 4 := by rw [← pow_mul]
      _ = (a * b ^ 7 * a) ^ 4 := by rw [h4]
      _ = a * (b ^ 7) ^ 4 * a := conj _ _
      _ = a * (b ^ 4) ^ 7 * a := by rw [← pow_mul, ← pow_mul]
      _ = (a * b ^ 4 * a) ^ 7 := (conj _ _).symm
      _ = (b ^ 7) ^ 7 := by rw [h]
      _ = b ^ 49 := by rw [← pow_mul]
  have e2 : b ^ 16 * b ^ 33 = b ^ 16 * 1 := by
    rw [← pow_add, mul_one]
    exact key.symm
  exact mul_left_cancel e2
