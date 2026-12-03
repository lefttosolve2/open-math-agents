import OMAStatements.S_mo_263974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ?_⟩
  · simp only [u]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [u, Matrix.det_fin_two_of]
  · constructor
    · intro h
      have := congrArg (fun M => M 0 1) h
      simpa [u] using this
    · rintro rfl
      rfl
