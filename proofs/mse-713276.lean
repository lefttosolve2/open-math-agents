import OMAStatements.S_mse_713276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_713276.main := by
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨1 / 2, 1, 1, one_pos, one_pos, by norm_num⟩
  · rintro x ⟨m, n, hm, hn, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_le_one (by linarith)]
    linarith
  · intro w hw
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - w))
    refine ⟨((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)),
      ⟨1, k + 1, one_pos, k.succ_pos, rfl⟩, ?_⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [lt_div_iff₀ (by linarith)]
    rw [div_lt_iff₀ (by linarith)] at hk
    nlinarith
