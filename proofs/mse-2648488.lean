import OMAStatements.S_mse_2648488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2648488.main := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨0, 1, 1, le_rfl, le_rfl, by norm_num⟩
  · rintro a ⟨m, n, hm, hn, rfl⟩
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  · intro w hw
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (w + 1) / 2 by linarith)
    refine ⟨_, ⟨1, N + 1, le_rfl, by omega, rfl⟩, ?_⟩
    push_cast
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ (by linarith)] at hN
    nlinarith
