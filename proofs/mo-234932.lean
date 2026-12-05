import OMAStatements.S_mo_234932

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have hT : ∑ i ∈ S, c i • T (v i) = T (∑ i ∈ S, c i • v i) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hT]
  constructor
  · have h := (T.symm : E →L[ℝ] E).le_opNorm (T (∑ i ∈ S, c i • v i))
    simpa using h
  · exact (T : E →L[ℝ] E).le_opNorm _
