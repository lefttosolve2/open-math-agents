import OMAStatements.S_arxiv_2112_14803

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    rfl
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 : t ^ 3 = 0 := by simpa using congr_fun h 0
      exact (pow_eq_zero_iff (by norm_num)).mp h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      simp
  · rintro ⟨a, b, h⟩
    have h0 : (1 : F) = 0 := by simpa using congr_fun h 0
    exact one_ne_zero h0
  · intro h
    have hmem : (![0, 1, k, 0] : Fin 4 → F) ∈ OMA.S_arxiv_2112_14803.line k := by
      refine ⟨0, 1, ?_⟩
      simp
    rw [h] at hmem
    have h1 : (1 : F) = 0 := by simpa using hmem.2
    exact one_ne_zero h1
