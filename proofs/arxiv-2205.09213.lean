import OMAStatements.S_arxiv_2205_09213

open OMA.S_arxiv_2205_09213 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have hspec : spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) = {1} := spectrum.one_eq
  have hoff : (insert 0 {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}
      : Set ℝ) = {0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨i, j, hij, _⟩)
      · exact h
      · exact absurd (Subsingleton.elim i j) hij
    · intro h; exact Or.inl h
  have H := h 1 1 1 0 Matrix.isSymm_one
    (by rw [hspec, Set.image_singleton, abs_one]; exact isGreatest_singleton) one_pos
    (by rw [hoff]; exact isGreatest_singleton)
  have hz : Bplus 1 1 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; simp [Bplus]
  have h2 := H.2.1
  rw [hz] at h2
  have := h2.2 (x := Finsupp.single 0 1) (by simp)
  simp at this
