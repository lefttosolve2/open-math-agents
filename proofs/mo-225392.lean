import OMAStatements.S_mo_225392

namespace OMA.P_mo_225392

open OMA.S_mo_225392

theorem solution : upper ∩ lower = torus ∧ upper ≠ lower ∧
  (∀ t : ℚ, t ≠ 0 → (!![t, 0; 0, t⁻¹] : Mat) ∈ upper ∩ lower) := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp [upper, lower, torus]
    tauto
  · intro heq
    let U : Mat := !![1, 1; 0, 1]
    have hU : U ∈ upper := by
      simp [upper, U, Matrix.det_fin_two]
    have hU' : U ∈ lower := heq ▸ hU
    have h01 : U 0 1 = 0 := hU'.2
    norm_num [U] at h01
  · intro t ht
    refine ⟨?_, ?_⟩
    · refine ⟨?_, by simp⟩
      simp [Matrix.det_fin_two, mul_inv_cancel₀ ht]
    · refine ⟨?_, by simp⟩
      simp [Matrix.det_fin_two, mul_inv_cancel₀ ht]

end OMA.P_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := OMA.P_mo_225392.solution
