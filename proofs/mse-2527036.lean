import OMAStatements.S_mse_2527036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2527036.main := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · refine ⟨1, ?_⟩
    simp only [Set.mem_setOf_eq]
    exact ⟨1, one_pos, by norm_num⟩
  · rintro x ⟨n, _, rfl⟩
    positivity
  · intro w hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw
    refine ⟨1 / ((n : ℝ) + 1), ?_, hn⟩
    simp only [Set.mem_setOf_eq]
    exact ⟨n + 1, n.succ_pos, by simp⟩
