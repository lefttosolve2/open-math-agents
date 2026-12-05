import OMAStatements.S_mo_362150
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  constructor
  · have h : {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp [abs_le]
    rw [h, Real.volume_Icc]
    norm_num
  · have h : {x : ℝ | |2*x| ≤ 1} = Set.Icc (-(1/2 : ℝ)) (1/2 : ℝ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [h, Real.volume_Icc]
    norm_num
