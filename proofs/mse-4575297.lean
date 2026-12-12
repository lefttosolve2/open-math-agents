import OMAStatements.S_mse_4575297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4575297.main := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have h3 := (h1.pow 2).add (h2.pow 2)
  rw [show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at h3
  refine h3.congr (fun n => ?_)
  simp only [div_pow]
