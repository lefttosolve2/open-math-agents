import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp
  · intro k l hkl
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> norm_num <;>
      first
      | exact Real.one_le_sqrt.mpr (by norm_num)
      | (rw [Real.one_le_sqrt]; norm_num)
      | skip
  · have h1 : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) = 1 := by
      rw [Int.floor_eq_iff]
      have h3 := Real.pi_gt_three
      have h4 := Real.pi_lt_four
      constructor
      · rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
      · rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith
    rw [h1]; norm_num
