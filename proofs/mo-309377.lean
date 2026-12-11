import OMAStatements.S_mo_309377

open OMA.S_mo_309377 in
theorem OMA.solution : type_of% @OMA.S_mo_309377.main := fun K hK ⟨D, _, h⟩ => hK (by
  have h₂ := h (![1, 0] + ![1, 0]) ![0, 1]
  rw [map_add, LinearMap.add_apply, h] at h₂
  norm_num [Matrix.det_fin_two, surfaceCurvature, Pi.add_apply] at h₂
  nlinarith [sq_nonneg K])
