import OMAStatements.S_arxiv_2210_09051
import Mathlib

open OMA.S_arxiv_2210_09051

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases hA with ⟨h00, h11, hdet⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [twist, corner, h00]
    · simp [twist, corner, h11]; norm_num
    · rw [Matrix.det_fin_two] at hdet ⊢
      simp [twist, corner, h00, h11] at hdet ⊢
      exact hdet
  · intro A hA
    rcases hA with ⟨h00, h11, hdet⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [untwist, corner, h00]
    · simp [untwist, corner, h11]; norm_num
    · rw [Matrix.det_fin_two] at hdet ⊢
      simp [untwist, corner, h00, h11] at hdet ⊢
      exact hdet
  · intro A _
    simp [untwist, twist]
  · intro A _
    simp [untwist, twist]
  · intro b x hmem
    have h00 : 1 + b * x = 0 := by
      have h := hmem.1
      simpa [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using h
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [twist, corner, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    · exact Or.inl h00
    · linear_combination h00
