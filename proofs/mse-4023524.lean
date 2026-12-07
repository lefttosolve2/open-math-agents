import OMAStatements.S_mse_4023524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4023524.main := by
  intro x h0 hrec
  have cf : ∀ n, x n = 5 / 4 - 3 / 4 * (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      norm_num
    | succ k ih =>
      rw [hrec, ih, pow_succ]
      ring
  refine ⟨5 / 4, ?_⟩
  have hp : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (hp.const_mul (3 / 4)).const_sub (5 / 4)
  simp only [mul_zero, sub_zero] at h
  exact h.congr (fun n => (cf n).symm)
