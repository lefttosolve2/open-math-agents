import OMAStatements.S_mse_2389166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2389166.main := by
  intro f hf
  have key : ∀ n, f n = (f 0 + 2 * f 1) / 3 + 2 * (f 0 - f 1) / 3 * (-1 / 2 : ℝ) ^ n ∧
      f (n + 1) = (f 0 + 2 * f 1) / 3 + 2 * (f 0 - f 1) / 3 * (-1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by ring, by rw [Nat.zero_add]; ring⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hf, ih.1, ih.2]
      ring
  have hr : Filter.Tendsto (fun n : ℕ => (-1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h := (hr.const_mul (2 * (f 0 - f 1) / 3)).const_add ((f 0 + 2 * f 1) / 3)
  rw [mul_zero, add_zero] at h
  exact h.congr (fun n => (key n).1.symm)
