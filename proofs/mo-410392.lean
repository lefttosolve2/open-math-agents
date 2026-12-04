import OMAStatements.S_mo_410392
import Mathlib

-- The four corners of the unit square; the floor bound follows from pi > 3.
theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp
  · intro k l hkl
    apply Real.le_sqrt_of_sq_le
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | (simp; try norm_num)
  · have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 := by
      rw [Int.floor_lt]
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    omega
