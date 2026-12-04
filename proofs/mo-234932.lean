import OMAStatements.S_mo_234932
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have e : ∑ i ∈ S, c i • T (v i) = T (∑ i ∈ S, c i • v i) := by simp [map_sum, map_smul]
  rw [e]
  constructor
  · calc ‖∑ i ∈ S, c i • v i‖ = ‖(T.symm : E →L[ℝ] E) (T (∑ i ∈ S, c i • v i))‖ := by simp
      _ ≤ ‖(T.symm : E →L[ℝ] E)‖ * ‖T (∑ i ∈ S, c i • v i)‖ := ContinuousLinearMap.le_opNorm _ _
  · exact ContinuousLinearMap.le_opNorm (T : E →L[ℝ] E) _
