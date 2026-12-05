import OMAStatements.S_mse_2411847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2411847.main := by
  intro n
  have key : (3 : ℤ) ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have hx : (2 : ℤ) ^ (3 ^ n) = 3 ^ (n + 1) * c - 1 := by linarith
      refine ⟨c * (3 ^ (2 * n + 1) * c ^ 2 - 3 ^ (n + 1) * c + 1), ?_⟩
      rw [pow_succ (3 : ℕ) n, pow_mul, hx]
      ring
  exact_mod_cast key
