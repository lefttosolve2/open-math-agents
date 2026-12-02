import OMAStatements.S_mo_97080
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97080.main) := by
  intro h
  have hs : OMA.S_mo_97080.SimilarToLaplacian (!![1, -2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨!![0, 0; 1, -1], !![1, 1; 0, 1], ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA : OMA.S_mo_97080.StarNegStable (!![1, -2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro z hz
    rw [Matrix.det_fin_two] at hz
    simp at hz
    have hz' : z * (z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hz' with h0 | h1
    · exact Or.inl h0
    · right
      have : z = -1 := by linear_combination h1
      rw [this]; norm_num
  have h2 := (h 2 _ hs).1 ![1, 0] hA (by intro i; fin_cases i <;> norm_num)
  have hM : (!![1, -2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, 0] =
      !![1, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  rw [hM] at h2
  have h3 := h2 1 (by
    rw [Matrix.det_fin_two]
    simp)
  norm_num at h3
