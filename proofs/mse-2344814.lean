import OMAStatements.S_mse_2344814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2344814.main := by
  intro x h1 hs i hi
  have key : ∀ j : ℕ, 1 ≤ j → (0 < x j ∧ ∑ k ∈ Finset.Icc 1 j, x k = 1 - (2 * (j : ℝ) - 1) * x j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num [h1]
    | succ n hn ih =>
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc : 0 < 1 - 3 / (2 * ((n : ℝ) + 1)) := by
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      rw [Finset.sum_Icc_succ_top (by omega), ih.2, hs n hn]
      refine ⟨mul_pos hc ih.1, ?_⟩
      push_cast
      field_simp
      ring
  obtain ⟨hp, hsum⟩ := key i hi
  rw [hsum]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : 0 < (2 * (i : ℝ) - 1) * x i := mul_pos (by linarith) hp
  linarith
