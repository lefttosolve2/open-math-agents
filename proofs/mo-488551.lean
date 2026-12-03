import OMAStatements.S_mo_488551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · rintro ⟨hd, h11⟩
      refine ⟨(g 0 1, 0, g 1 0), ?_⟩
      rw [Matrix.det_fin_two, h11] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> first | linear_combination hd | linear_combination -hd | rfl
  · simp [Matrix.det_fin_two]
  · intro a b c h
    have := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
