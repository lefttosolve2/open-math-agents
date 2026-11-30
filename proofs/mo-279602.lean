import OMAStatements.S_mo_279602
import Mathlib

open OMA.S_mo_279602 in
theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    calc ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Complex.norm_cpow_of_ne_zero hz0, hz]
          simp
      _ = N := by simp
  · unfold S
    simp [Complex.one_cpow]
