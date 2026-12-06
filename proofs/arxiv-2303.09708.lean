import OMAStatements.S_arxiv_2303_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _hn
  have hcomm : Commute (OMA.S_arxiv_2303_09708.A n)
      (OMA.S_arxiv_2303_09708.C * OMA.S_arxiv_2303_09708.R) := by
    rw [Commute, SemiconjBy]
    apply Subtype.ext
    show !![1, 1 + 2 * Real.cos (Real.pi / n); 0, 1] * (!![-1, 1; -1, 0] * !![0, -1; 1, 0]) =
      !![-1, 1; -1, 0] * !![0, -1; 1, 0] * !![1, 1 + 2 * Real.cos (Real.pi / n); 0, 1]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨hcomm, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc]
  rw [hcomm.eq]
  simp [← mul_assoc]
