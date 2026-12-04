import OMAStatements.S_mo_478867

open OMA.S_mo_478867

theorem OMA.solution : type_of% @OMA.S_mo_478867.main := by
  constructor
  · intro R _ A B C D _ _ _ _ _ _ _ _ f g j h h' t a b c k k' p q l hg hj hb hc hq
    refine ⟨by simp, ?_, ?_, ⟨zero_add h, add_zero h⟩, add_assoc h h' t,
      by simp, by simp, by simp, ?_, ?_⟩
    · rw [hj, hg]
      simp only [two_nsmul]
      abel
    · simp only [hg, hb, two_nsmul, LinearMap.comp_add, LinearMap.add_comp]
      abel
    · simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
      abel
    · simp only [hg, hc, two_nsmul, LinearMap.comp_add, LinearMap.add_comp]
      abel
  · refine ⟨0, 2 • LinearMap.id, LinearMap.id, ?_, ?_, by simp⟩
    · intro he
      have hv := congrArg (fun m : ℤ →ₗ[ℤ] ℤ => m 1) he
      norm_num [two_nsmul] at hv
    · intro he
      have hv := congrArg (fun m : ℤ →ₗ[ℤ] ℤ => m 1) he
      norm_num at hv
