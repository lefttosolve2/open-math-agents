import OMAStatements.S_mse_2997083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2997083.main := by
  intro x h1 hrec
  have lb : ∀ n : ℕ, 1 ≤ n → 3 + ((n : ℝ) - 1) / 2 ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ m hm ih =>
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h3 : 3 ≤ x m := by linarith
      rw [hrec m hm]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℝ) ≤ x m + 1)]
  refine ⟨fun n hn => ?_, ⟨3, fun n hn => ?_⟩, fun M => ?_⟩
  · have hm' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 3 ≤ x n := by linarith [lb n hn]
    rw [hrec n hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℝ) ≤ x n + 1)]
  · have hm' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [lb n hn]
  · obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
    refine ⟨k + 1, by omega, ?_⟩
    have := lb (k + 1) (by omega)
    push_cast at this
    linarith
