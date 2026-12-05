import OMAStatements.S_mo_234932
import Mathlib

/-!
# Proof for MO 234932

Establishes the two-sided operator-norm bounds for finite linear combinations
under a continuous linear equivalence `T : E ≃L[ℝ] E` via linearity of `T` and
`ContinuousLinearMap.le_opNorm`.
-/

/-- Proof of `OMA.S_mo_234932.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have hlin : (T : E →L[ℝ] E) (∑ i ∈ S, c i • v i) = ∑ i ∈ S, c i • T (v i) := by
    simp [map_sum, map_smul]
  constructor
  · have hinv : ∑ i ∈ S, c i • v i = (T.symm : E →L[ℝ] E) (∑ i ∈ S, c i • T (v i)) := by
      rw [← hlin]
      exact (T.symm_apply_apply _).symm
    conv_lhs => rw [hinv]
    exact (T.symm : E →L[ℝ] E).le_opNorm _
  · rw [← hlin]
    exact (T : E →L[ℝ] E).le_opNorm _
