import OMAStatements.S_mse_4257225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4257225.main := by
  have hb : BddBelow (Set.range fun n : ℕ => (1 : ℝ) / 2 ^ n) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine this.congr (fun n => ?_)
    rw [one_div_pow]
  apply le_antisymm
  · exact ge_of_tendsto' ht (fun n => csInf_le hb ⟨n, rfl⟩)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; positivity)
