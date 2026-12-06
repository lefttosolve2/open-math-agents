import OMAStatements.S_mo_431768
import Mathlib

/-!
# Proof of MO 431768: Nonnegative matrices in the Grothendieck comparison

1. Applies Cauchy-Schwarz (`real_inner_le_norm_mul_norm`) termwise for unit vectors `x i, y j`.
2. Evaluates `⟪u, u⟫_ℝ = ‖u‖ ^ 2 = 1` for unit `u`.
3. Simplifies `M i j * 1 * 1 = M i j`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hcs : ⟪x i, y j⟫_ℝ ≤ 1 := by
      have hsq : 0 ≤ ‖x i - y j‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, hx i, hy j] at hsq
      linarith
    simpa using mul_le_mul_of_nonneg_left hcs (hM i j)
  · intro u hu
    simp [hu]
  · simp
