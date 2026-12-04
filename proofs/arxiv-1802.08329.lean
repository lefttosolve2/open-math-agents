import OMAStatements.S_arxiv_1802_08329

open OMA.S_arxiv_1802_08329

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  by_cases h : m ≤ i ∨ n < m
  · simp only [fitting, if_pos h, Ideal.map_top]
  · simp only [fitting, if_neg h, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨r, c, rfl⟩
      refine ⟨(A.submatrix r c).det, ⟨r, c, rfl⟩, ?_⟩
      exact RingHom.map_det _ _
    · rintro ⟨y, ⟨r, c, rfl⟩, rfl⟩
      exact ⟨r, c, (RingHom.map_det (Ideal.Quotient.mk I) (A.submatrix r c)).symm⟩
