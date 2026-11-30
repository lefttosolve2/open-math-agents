import OMAStatements.S_mo_410392
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Pi.Bounds

-- The four corners of the unit square; any two differ by 1 in some coordinate. And 5/π < 2.

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k l hkl
    rw [Real.one_le_sqrt]
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | norm_num
  · have h3 := Real.pi_gt_three
    have hfl : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 2 := by
      rw [Int.floor_lt]
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    omega
