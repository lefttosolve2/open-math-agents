import OMAStatements.S_arxiv_2210_09051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by

  have c00 : OMA.S_arxiv_2210_09051.corner 0 0 = 0 := by simp [OMA.S_arxiv_2210_09051.corner]
  have c01 : OMA.S_arxiv_2210_09051.corner 0 1 = 0 := by simp [OMA.S_arxiv_2210_09051.corner]
  have c10 : OMA.S_arxiv_2210_09051.corner 1 0 = 0 := by simp [OMA.S_arxiv_2210_09051.corner]
  have c11 : OMA.S_arxiv_2210_09051.corner 1 1 = 1 := by simp [OMA.S_arxiv_2210_09051.corner]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨h0, h1, hd⟩
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · show (A + OMA.S_arxiv_2210_09051.corner) 0 0 = 0
      rw [Matrix.add_apply, h0, c00, add_zero]
    · show (A + OMA.S_arxiv_2210_09051.corner) 1 1 = 2
      rw [Matrix.add_apply, h1, c11]
      norm_num
    · show (A + OMA.S_arxiv_2210_09051.corner).det = 1
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, c00, c01, c10, c11, h0, h1] at hd ⊢
      linear_combination hd
  · rintro A ⟨h0, h1, hd⟩
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · show (A - OMA.S_arxiv_2210_09051.corner) 0 0 = 0
      rw [Matrix.sub_apply, h0, c00, sub_zero]
    · show (A - OMA.S_arxiv_2210_09051.corner) 1 1 = 1
      rw [Matrix.sub_apply, h1, c11]
      norm_num
    · show (A - OMA.S_arxiv_2210_09051.corner).det = 1
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, c00, c01, c10, c11, h0, h1] at hd ⊢
      linear_combination hd
  · intro A _
    show A + OMA.S_arxiv_2210_09051.corner - OMA.S_arxiv_2210_09051.corner = A
    exact add_sub_cancel_right A _
  · intro A _
    show A - OMA.S_arxiv_2210_09051.corner + OMA.S_arxiv_2210_09051.corner = A
    exact sub_add_cancel A _
  · rintro b x ⟨h0, h1, hd⟩
    have hbx : 1 + b * x = 0 := by
      simpa [OMA.S_arxiv_2210_09051.upper, OMA.S_arxiv_2210_09051.lower, Matrix.mul_apply, Fin.sum_univ_two] using h0
    show OMA.S_arxiv_2210_09051.upper b * OMA.S_arxiv_2210_09051.lower x + OMA.S_arxiv_2210_09051.corner
      = OMA.S_arxiv_2210_09051.upper b * OMA.S_arxiv_2210_09051.lower x * OMA.S_arxiv_2210_09051.upper (-b)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_arxiv_2210_09051.upper, OMA.S_arxiv_2210_09051.lower, OMA.S_arxiv_2210_09051.corner,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | (left; linear_combination hbx) | linear_combination hbx
