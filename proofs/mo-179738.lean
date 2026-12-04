import OMAStatements.S_mo_179738

open OMA.S_mo_179738 in
theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro a b c ⟨ha,hab,hbc,hc⟩
    refine ⟨?_,by norm_num [plateau],by norm_num [plateau]⟩
    intro x y hxy
    unfold plateau
    split_ifs <;> linarith
  · rintro a b c d e f ⟨ha,hab,hbc,hc⟩ ⟨hd,hde,hef,hf⟩
    refine ⟨⟨mul_nonneg ha hd, mul_le_mul hab hde hd (ha.trans hab),
      mul_le_mul hbc hef (hd.trans hde) ((ha.trans hab).trans hbc),
      by simpa using mul_le_mul hc hf ((hd.trans hde).trans hef) zero_le_one⟩, ?_⟩
    intro x
    unfold plateau
    split_ifs <;> ring
  · rintro a b c ⟨ha,hab,hbc,hc⟩
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
    intro x
    unfold plateau
    split_ifs <;> linarith
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have h₁ := congrFun h (3/10)
    have h₂ := congrFun h (1/2)
    have h₃ := congrFun h (7/10)
    norm_num [plateau] at h₁ h₂ h₃
    simp [h₁,h₂,h₃]
