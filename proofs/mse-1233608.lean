import OMAStatements.S_mse_1233608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1233608.main := by
  intro n
  constructor
  · intro h
    rw [show n ^ 2 + 4 * n = n * (n + 4) by ring, Nat.prime_mul_iff] at h
    omega
  · rintro rfl
    norm_num
