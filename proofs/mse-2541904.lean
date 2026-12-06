import OMAStatements.S_mse_2541904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2541904.main := by
  ext y
  simp only [Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    have hp : 0 < |x| + 1 := by positivity
    constructor
    · rw [lt_div_iff₀ hp]
      linarith [neg_abs_le x]
    · rw [div_lt_iff₀ hp]
      linarith [le_abs_self x]
  · rintro ⟨h1, h2⟩
    have hy : |y| < 1 := abs_lt.mpr ⟨h1, h2⟩
    have hp : 0 < 1 - |y| := by linarith
    refine ⟨y / (1 - |y|), ?_⟩
    have habs : |y / (1 - |y|)| = |y| / (1 - |y|) := by rw [abs_div, abs_of_pos hp]
    rw [habs]
    have hden : |y| / (1 - |y|) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg y) hp.le) one_pos).ne'
    have ht : (1 - |y|) * (1 - |y|)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    rw [div_eq_iff hden]
    linear_combination y * ht
