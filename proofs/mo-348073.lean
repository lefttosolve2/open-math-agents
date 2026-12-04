import OMAStatements.S_mo_348073

open OMA.S_mo_348073

namespace OMA.P_mo_348073
end OMA.P_mo_348073

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h !![1,1;0,1] (by simp [Matrix.det_fin_two])
  have h1 := hc ![1,0] (by intro h; have := congrFun h 0; simp at this)
  have h2 := hc ![0,1] (by intro h; have := congrFun h 1; simp at this)
  have e1 : (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1,0] = ![1,0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e1] at h1
  have hc0 : c = 0 := by simpa using h1
  rw [hc0, add_zero] at h2
  have := congrFun (hf h2) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
