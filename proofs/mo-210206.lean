import OMAStatements.S_mo_210206

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨fun d V _ _ b => ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩, ?_⟩
  intro V _ _ r hr
  obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
    by_contra h; push Not at h; exact hr (LinearMap.ext h)
  refine ⟨(r v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv], fun x => ?_⟩
  have hw : r ((r v)⁻¹ • v) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, by simp, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  · rintro z hz
    apply Subtype.ext
    exact eq_sub_of_add_eq hz.symm
