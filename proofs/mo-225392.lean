import OMAStatements.S_mo_225392

open OMA.S_mo_225392

namespace OMA.P_mo_225392
end OMA.P_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp only [upper, lower, torus, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  · intro h
    have h1 : (!![1,1;0,1] : Mat) ∈ upper := by simp [upper, Matrix.det_fin_two]
    rw [h] at h1
    simp [lower] at h1
  · intro t ht
    simp [upper, lower, Matrix.det_fin_two, ht]
