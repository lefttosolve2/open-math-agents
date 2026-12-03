import OMAStatements.S_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u,v,hu,_,rfl,h⟩
      exact mul_left_cancel₀ hu (h.trans (mul_comm _ _))
    · rintro rfl
      exact ⟨1,1,one_ne_zero,one_ne_zero,rfl,by simp⟩
  · intro l u v hv _ h _
    subst v
    have he : u*(u-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl ⟨h,h⟩
    · exact Or.inr ⟨sub_eq_zero.mp h, sub_eq_zero.mp h⟩
