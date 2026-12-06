import OMAStatements.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hsurj
  have hle : Module.finrank ℝ (Fin 15 → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simp at hle
