import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp
  · intro k l hkl
    rw [Real.one_le_sqrt]
    fin_cases k <;> fin_cases l <;> first
      | exact absurd rfl hkl
      | norm_num
  · have h : Int.floor (((1 : ℝ) + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 := by
      rw [Int.floor_lt]
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith [Real.pi_gt_three]
    omega
