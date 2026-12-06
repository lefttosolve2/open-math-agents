import OMAStatements.S_mo_431768
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h : ⟪x i, y j⟫_ℝ ≤ 1 := by
      simpa [hx i, hy j] using real_inner_le_norm (x i) (y j)
    nlinarith [hM i j]
  · intro u hu
    simp [real_inner_self_eq_norm_mul_norm, hu]
  · simp