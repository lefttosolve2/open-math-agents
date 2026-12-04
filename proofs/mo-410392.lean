import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  have hf : Int.floor ((1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2)) = 1 := by
    rw [show (1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2) = 5 / Real.pi by norm_num, Int.floor_eq_iff]
    constructor
    · rw [Int.cast_one, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_le_four]
    · rw [Int.cast_one, div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], fun k => ?_, fun k l hkl => ?_, by rw [hf]; norm_num⟩
  · fin_cases k <;> norm_num
  · fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | norm_num
