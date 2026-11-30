import OMAStatements.S_arxiv_2611_31546
import Mathlib

/-!
# arxiv-2611.31546: a quadratic discriminant bound on the bidisk

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2611.31546, Example 1 (Yunping Jiang, Zhe Wang)

Proof sketch. `‖-(z - w)^2‖ = ‖z - w‖^2 ≤ (‖z‖ + ‖w‖)^2 ≤ 4`, and `z = 1`, `w = -1`
gives `‖-(2)^2‖ = 4`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31546.main := by
  refine ⟨fun z w hz hw => ?_, ?_⟩
  · rw [norm_neg, norm_pow]
    have h0 := norm_nonneg (z - w)
    have ht : ‖z - w‖ ≤ 2 := by linarith [norm_sub_le z w]
    nlinarith
  · rw [norm_neg, norm_pow]
    have h : (1 : ℂ) - (-1) = 2 := by norm_num
    rw [h]
    norm_num
