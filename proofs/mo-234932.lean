import OMAStatements.S_mo_234932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have h : ∑ i ∈ S, c i • T (v i) = T (∑ i ∈ S, c i • v i) := by
    simp [map_sum, map_smul]
  rw [h]
  constructor
  · have h2 := (T.symm : E →L[ℝ] E).le_opNorm (T (∑ i ∈ S, c i • v i))
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h2
    exact h2
  · exact (T : E →L[ℝ] E).le_opNorm _
