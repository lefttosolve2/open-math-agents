import OMAStatements.S_mo_362150
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  constructor
  · have : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by
      ext x; simp [abs_le]
    rw [this, Real.volume_Icc]; norm_num
  · have : {x : ℝ | |2*x| ≤ 1} = Set.Icc (-1/2) (1/2) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [this, Real.volume_Icc]; norm_num
