import OMAStatements.S_mse_683023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_683023.main := by
  rintro x ⟨N, hN⟩
  rw [← cauchySeq_shift N]
  refine cauchySeq_of_le_geometric_two (C := 2) (fun n => ?_)
  show dist (x (n + N)) (x (n + 1 + N)) ≤ 2 / 2 / 2 ^ n
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : |x (n + 1 + N) - x (n + N)| < 1 / 2 ^ (n + N) := by
    have h := hN (n + N) (by omega)
    rwa [show n + N + 1 = n + 1 + N by omega] at h
  have h2 : (1 : ℝ) / 2 ^ (n + N) ≤ 2 / 2 / 2 ^ n := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, pow_add]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  linarith
