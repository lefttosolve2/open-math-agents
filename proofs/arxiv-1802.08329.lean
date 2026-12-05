import OMAStatements.S_arxiv_1802_08329

open OMA.S_arxiv_1802_08329

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold fitting
  split
  · exact (Ideal.map_top _).symm
  · rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨rows, cols, hx⟩
      refine ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩, ?_⟩
      rw [RingHom.map_det]
      exact hx
    · rintro ⟨_, ⟨rows, cols, rfl⟩, rfl⟩
      exact ⟨rows, cols, ((Ideal.Quotient.mk I).map_det (A.submatrix rows cols)).symm⟩

