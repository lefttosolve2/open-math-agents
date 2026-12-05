import OMAStatements.S_mo_182360

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hs
  refine ⟨by ring, ?_, ?_⟩
  · by_contra h
    push_neg at h
    rcases h with ⟨hb,ha,hd,hc⟩
    have hc' : c = 0 := (mul_eq_zero.mp hc).resolve_left (ne_of_gt hk)
    have hd' : d = 0 := by
      have hkd : k*d = 0 := by linarith
      exact (mul_eq_zero.mp hkd).resolve_left (ne_of_gt hk)
    have hb' : b = 0 := by linarith
    simp [ha,hb',hc',hd'] at hs
  · intro t
    constructor
    · have h := Real.sin_sq_add_cos_sq t
      linear_combination (a^2+b^2)*h
    · have h := Real.sin_sq_add_cos_sq (k*t)
      linear_combination (c^2+d^2)*h