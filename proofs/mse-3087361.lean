import OMAStatements.S_mse_3087361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3087361.main := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, ge_iff_le, Nat.le_div_iff_mul_le (Nat.factorial_pos n)]
  calc n ^ k * Nat.factorial n ≤ (n + 1) ^ k * Nat.factorial n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
    _ = Nat.factorial n * (n + 1) ^ k := mul_comm _ _
    _ ≤ Nat.factorial (n + k) := Nat.factorial_mul_pow_le_factorial
