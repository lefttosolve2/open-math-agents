import OMAStatements.S_mse_4071612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4071612.main := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hx : (10 : ℤ) ^ (3 ^ k) = 9 * 3 ^ k * c + 1 := by linarith
    have e : (10 : ℤ) ^ (3 ^ (k + 1)) = ((10 : ℤ) ^ (3 ^ k)) ^ 3 := by
      rw [← pow_mul, pow_succ]
    refine ⟨c * (1 + 9 * 3 ^ k * c + 27 * (3 ^ k) ^ 2 * c ^ 2), ?_⟩
    rw [e, hx]
    ring
