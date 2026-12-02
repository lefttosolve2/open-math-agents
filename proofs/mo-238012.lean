import OMAStatements.S_mo_238012

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  let G : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    {!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1],
     !![1, 0; 1, 1], !![1, 1; 1, 0], !![0, 1; 1, 1]}
  have hG : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 ↔ M ∈ G := by decide
  have hmain : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (∃ B ∈ G, ∃ C ∈ G, ∃ D ∈ G, B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
    decide
  intro A
  rw [← hmain A]
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, (hG B).mp hB, C, (hG C).mp hC, D, (hG D).mp hD, hBC, hBD, hCD, hA⟩
  · rintro ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, C, D, (hG B).mpr hB, (hG C).mpr hC, (hG D).mpr hD, hBC, hBD, hCD, hA⟩
