import OMAStatements.S_mse_4298951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4298951.main := by
  intro a h0 h1 h
  have hf : ∀ n, a n = 9 / 5 - 4 / 5 * (-1 / 4 : ℝ) ^ n ∧ a (n + 1) = 9 / 5 - 4 / 5 * (-1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> norm_num [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, h k, ih.1, ih.2]
      ring
  have ht : Filter.Tendsto a Filter.atTop (nhds (9 / 5)) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |(-1 / 4 : ℝ)| < 1 by norm_num [abs_div])
    have := (hg.const_mul (4 / 5)).const_sub (9 / 5)
    rw [mul_zero, sub_zero] at this
    exact this.congr (fun n => ((hf n).1).symm)
  exact ⟨ht.cauchySeq, ht⟩
