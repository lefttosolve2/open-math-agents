import OMAStatements.S_arxiv_2210_09051

namespace OMA.P_arxiv_2210_09051

open OMA.S_arxiv_2210_09051

theorem solution :
    Set.MapsTo twist (cell 1) (cell 2) ∧
    Set.MapsTo untwist (cell 2) (cell 1) ∧
    Set.LeftInvOn untwist twist (cell 1) ∧
    Set.RightInvOn untwist twist (cell 2) ∧
    ∀ b x : ℂ, upper b * lower x ∈ cell 1 →
      twist (upper b * lower x) = upper b * lower x * upper (-b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨h00, h11, hdet⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [twist, corner, h00]
    · simp [twist, corner, h11]; norm_num
    · rw [Matrix.det_fin_two] at hdet ⊢
      simp [twist, corner, h00, h11] at hdet ⊢
      exact hdet
  · rintro A ⟨h00, h11, hdet⟩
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
  · rintro b x ⟨h00, -, -⟩
    have hbx : 1 + b * x = 0 := by
      simpa [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using h00
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist, corner, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    · exact Or.inl hbx
    · linear_combination hbx

end OMA.P_arxiv_2210_09051

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := OMA.P_arxiv_2210_09051.solution
