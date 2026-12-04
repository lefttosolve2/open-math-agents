import OMAStatements.S_arxiv_2405_04331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℝ, Y = !![a, b; c, d] :=
    ⟨Y 0 0, Y 0 1, Y 1 0, Y 1 1, Matrix.eta_fin_two Y⟩
  have h : a + d = 0 := by
    simpa [Matrix.trace_fin_two] using hY
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd : d = -a := by linarith
  subst hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_arxiv_2405_04331.J, OMA.S_arxiv_2405_04331.rotTwo,
      OMA.S_arxiv_2405_04331.rotFour, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.transpose_apply, Matrix.smul_apply]
  · linear_combination (b / 2) * hs
  · linear_combination (-a / 2) * hs
  · linear_combination (-a / 2) * hs
  · linear_combination (-c / 2) * hs
