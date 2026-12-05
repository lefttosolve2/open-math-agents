import OMAStatements.S_mse_707604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_707604.main := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) (1 / (1 - x)))
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨n, ?_, ?_⟩
    · have h3 : 1 / x < n := lt_of_le_of_lt (le_max_left _ _) hn
      rw [div_lt_iff₀ h0] at h3
      rw [div_le_iff₀ hn2]
      nlinarith
    · have h3 : 1 / (1 - x) < n := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_lt_iff₀ (by linarith)] at h3
      have h4 : 1 / ((n : ℝ) + 2) ≤ 1 - x := by
        rw [div_le_iff₀ hn2]
        nlinarith
      linarith
