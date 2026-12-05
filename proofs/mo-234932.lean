import OMAStatements.S_mo_234932
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  constructor
  · have h : (∑ i ∈ S, c i • v i) = T.symm (∑ i ∈ S, c i • T (v i)) := by
      simp [map_sum, map_smul]
    rw [h]
    exact (T.symm : E →L[ℝ] E).le_opNorm _
  · have h : (∑ i ∈ S, c i • T (v i)) = T (∑ i ∈ S, c i • v i) := by
      simp [map_sum, map_smul]
    rw [h]
    exact (T : E →L[ℝ] E).le_opNorm _
