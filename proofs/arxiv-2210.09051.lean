import OMAStatements.S_arxiv_2210_09051

open OMA.S_arxiv_2210_09051 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  have hdet : ∀ A : Mat, A 0 0 = 0 → (A + corner).det = A.det := by
    intro A h0
    simp [Matrix.det_fin_two, corner, h0]
  have hdet' : ∀ A : Mat, A 0 0 = 0 → (A - corner).det = A.det := by
    intro A h0
    simp [Matrix.det_fin_two, corner, h0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [twist, corner, h0]
    · simp [twist, corner, h1]; norm_num
    · rw [twist, hdet A h0, hd]
  · intro A ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [untwist, corner, h0]
    · simp [untwist, corner, h1]; norm_num
    · rw [untwist, hdet' A h0, hd]
  · intro A _; simp [twist, untwist]
  · intro A _; simp [twist, untwist]
  · intro b x ⟨h0, h1, hd⟩
    have e : upper b * lower x = !![1 + b * x, b; x, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upper, lower]
    rw [e] at h0 ⊢
    simp at h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist, corner, upper, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact Or.inl h0 | linear_combination h0 | linear_combination (-h0) |
        linear_combination b * h0 | linear_combination (-b) * h0
