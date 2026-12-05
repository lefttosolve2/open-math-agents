import OMAStatements.S_mo_225392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, OMA.S_mo_225392.upper,
      OMA.S_mo_225392.lower, OMA.S_mo_225392.torus]
    tauto
  · intro h
    have hm : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      simp [OMA.S_mo_225392.upper, Matrix.det_fin_two_of]
    rw [h] at hm
    simp [OMA.S_mo_225392.lower] at hm
  · intro t ht
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_225392.upper, Matrix.det_fin_two_of, mul_inv_cancel₀ ht]
    · simp [OMA.S_mo_225392.lower, Matrix.det_fin_two_of, mul_inv_cancel₀ ht]
