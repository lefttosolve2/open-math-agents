import OMAStatements.S_mo_182360

namespace OMA.P_mo_182360

open OMA.S_mo_182360

theorem solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hnorm
  refine ⟨by ring, ?_, ?_⟩
  · by_contra h
    push_neg at h
    rcases h with ⟨hb, ha, hd, hc⟩
    have hd0 : d = 0 := by nlinarith
    have hc0 : c = 0 := by nlinarith
    have hb0 : b = 0 := by linarith
    subst ha hb0 hc0 hd0
    norm_num at hnorm
  · intro t
    constructor
    · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
    · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)


end OMA.P_mo_182360

theorem OMA.solution : type_of% @OMA.S_mo_182360.main :=
  OMA.P_mo_182360.solution
