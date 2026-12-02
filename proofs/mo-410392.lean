import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  let x : Fin 4 → ℝ × ℝ := ![(0,0),(0,1),(1,0),(1,1)]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [x]
  · intro k l h
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    fin_cases k <;> fin_cases l <;> first | exact (h rfl).elim | norm_num [x]
  · have hπ := Real.pi_gt_three
    have h : (1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2) < 3 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      norm_num
      linarith
    have hh : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 := Int.floor_lt.mpr (by exact_mod_cast h)
    omega
