import OMAStatements.S_mo_431768
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have h1 : ⟪x i, y j⟫_ℝ ≤ 1 := by
      calc ⟪x i, y j⟫_ℝ ≤ ‖x i‖ * ‖y j‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hx, hy, one_mul]
    calc M i j * ⟪x i, y j⟫_ℝ ≤ M i j * 1 := mul_le_mul_of_nonneg_left h1 (hM i j)
      _ = M i j := mul_one _
  · intro u hu
    simp [hu]
  · simp
