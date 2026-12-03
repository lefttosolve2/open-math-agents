import OMAStatements.S_arxiv_2303_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _hn
  set a : ℝ := 1 + 2 * Real.cos (Real.pi / n) with ha
  have hA : ((OMA.S_arxiv_2303_09708.A n : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, a; 0, 1] := rfl
  have hC : ((OMA.S_arxiv_2303_09708.C : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 1; -1, 0] := rfl
  have hR : ((OMA.S_arxiv_2303_09708.R : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl
  clear_value a
  constructor
  · unfold Commute SemiconjBy
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, hA, hC, hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring
  · apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hA, hC, hR,
      Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring
