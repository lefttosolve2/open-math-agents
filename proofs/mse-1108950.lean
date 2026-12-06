import OMAStatements.S_mse_1108950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1108950.main := by
  intro G _ i h0 h1 h2 a b
  have k1 : ∀ n : ℕ, (∀ x y : G, (x * y) ^ n = x ^ n * y ^ n) →
      (∀ x y : G, (x * y) ^ (n + 1) = x ^ (n + 1) * y ^ (n + 1)) → ∀ x y : G, y ^ n * x = x * y ^ n := by
    intro n hn hn1 x y
    have e2 : x ^ n * (y ^ n * x) * y = x ^ n * (x * y ^ n) * y := by
      calc x ^ n * (y ^ n * x) * y = (x * y) ^ n * (x * y) := by
            rw [hn]
            simp only [mul_assoc]
        _ = (x * y) ^ (n + 1) := (pow_succ _ _).symm
        _ = x ^ (n + 1) * y ^ (n + 1) := hn1 x y
        _ = x ^ n * (x * y ^ n) * y := by
            rw [pow_succ, pow_succ]
            simp only [mul_assoc]
    exact mul_left_cancel (mul_right_cancel e2)
  have c1 := k1 i h0 h1
  have c2 := k1 (i + 1) h1 h2
  have e3 : b * a * b ^ i = a * b * b ^ i := by
    calc b * a * b ^ i = b * (b ^ i * a) := by
          rw [c1 a b]
          simp only [mul_assoc]
      _ = b ^ (i + 1) * a := by
          rw [pow_succ']
          simp only [mul_assoc]
      _ = a * b ^ (i + 1) := c2 a b
      _ = a * b * b ^ i := by
          rw [pow_succ']
          simp only [mul_assoc]
  exact (mul_right_cancel e3).symm
