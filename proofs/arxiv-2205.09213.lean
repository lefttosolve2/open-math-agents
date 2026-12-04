import OMAStatements.S_arxiv_2205_09213
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by

  intro h
  have hs : IsGreatest ((fun μ : ℝ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
    rw [spectrum.one_eq]
    simp [IsGreatest, upperBounds]
  have hb : IsGreatest (insert (0 : ℝ)
      {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) 0 := by
    constructor
    · simp
    · rintro x (rfl | ⟨i, j, hij, rfl⟩)
      · exact le_rfl
      · exact absurd (Subsingleton.elim i j) hij
  have h1 := (h 1 1 1 0 Matrix.isSymm_one hs one_pos hb).2.1.det_pos
  simp [OMA.S_arxiv_2205_09213.Bplus] at h1
