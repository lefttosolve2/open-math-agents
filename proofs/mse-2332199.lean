import OMAStatements.S_mse_2332199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2332199.main := by
  intro M _ A B h h4
  have hA : A * A ^ 3 = 1 := by
    rw [← pow_succ']
    exact h4
  have hCA : A ^ 3 * A = 1 := by
    rw [← pow_succ]
    exact h4
  have key : ∀ X : M, (A * X * A ^ 3) ^ 2 = A * X ^ 2 * A ^ 3 := by
    intro X
    calc (A * X * A ^ 3) ^ 2 = A * X * (A ^ 3 * A) * X * A ^ 3 := by
          rw [sq]
          simp only [mul_assoc]
      _ = A * X ^ 2 * A ^ 3 := by rw [hCA, mul_one, sq, mul_assoc A X X]
  have hB : B = A * B ^ 2 * A ^ 3 := by
    calc B = B * (A * A ^ 3) := by rw [hA, mul_one]
      _ = A * B ^ 2 * A ^ 3 := by rw [← mul_assoc, ← h]
  have step : ∀ X : M, X = A * X ^ 2 * A ^ 3 → X ^ 2 = A * (X ^ 2) ^ 2 * A ^ 3 := by
    intro X hX
    calc X ^ 2 = (A * X ^ 2 * A ^ 3) ^ 2 := by rw [← hX]
      _ = A * (X ^ 2) ^ 2 * A ^ 3 := key _
  have h1 := step B hB
  have h2 := step _ h1
  have h3 := step _ h2
  have e : B = A ^ 4 * (((B ^ 2) ^ 2) ^ 2) ^ 2 * (A ^ 3) ^ 4 := by
    calc B = A * (A * (A * (A * (((B ^ 2) ^ 2) ^ 2) ^ 2 * A ^ 3) * A ^ 3) * A ^ 3) * A ^ 3 := by
          rw [← h3, ← h2, ← h1, ← hB]
      _ = A ^ 4 * (((B ^ 2) ^ 2) ^ 2) ^ 2 * (A ^ 3) ^ 4 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hC4 : (A ^ 3) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
  rw [h4, hC4, one_mul, mul_one] at e
  calc B ^ 16 = (((B ^ 2) ^ 2) ^ 2) ^ 2 := by norm_num [← pow_mul]
    _ = B := e.symm
