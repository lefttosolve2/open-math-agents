import OMAStatements.S_mse_1947502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1947502.main := by
  have hmem : (1 / 4 : ℝ) ∈ {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m * n : ℝ) / (1 + m + 2 * n)} := by
    simp only [Set.mem_setOf_eq]
    exact ⟨1, 1, le_refl _, le_refl _, by norm_num⟩
  refine IsLeast.isGLB ⟨hmem, ?_⟩
  intro x hx
  obtain ⟨m, n, hm, hn, rfl⟩ := hx
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hn')]
