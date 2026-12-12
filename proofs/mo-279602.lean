import OMAStatements.S_mo_279602
import Mathlib

open OMA.S_mo_279602 in
theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
    have key : ∀ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ = 1 := by
      intro n _
      rw [Complex.norm_cpow_of_ne_zero hz0, hz, Complex.ofReal_re, Complex.ofReal_im,
        Real.one_rpow, mul_zero, Real.exp_zero, div_one]
    calc ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl key
      _ = N := by simp
  · simp [S, Complex.one_cpow]
