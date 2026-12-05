import OMAStatements.S_mo_225392
import Mathlib

open OMA.S_mo_225392 in
theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m; simp only [upper, lower, torus, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
  · intro h
    have hm : (!![1, 1; 0, 1] : Mat) ∈ upper := by
      simp [upper, Matrix.det_fin_two]
    rw [h] at hm
    simp [lower] at hm
  · intro t ht
    simp [upper, lower, Matrix.det_fin_two, ht]
