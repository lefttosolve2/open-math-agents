import OMAStatements.S_mo_362150

namespace OMA.P_mo_362150

open MeasureTheory
open scoped ENNReal

theorem solution : type_of% @OMA.S_mo_362150.main := by
  constructor
  · have h1 : {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [abs_le]
    rw [h1, Real.volume_Icc]
    norm_num
  · have h2 : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [h2, Real.volume_Icc]
    norm_num

end OMA.P_mo_362150

theorem OMA.solution : type_of% @OMA.S_mo_362150.main :=
  OMA.P_mo_362150.solution
