import OMAStatements.S_mse_3566870

open OMA.S_mse_3566870

theorem OMA.solution : type_of% @OMA.S_mse_3566870.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U _ F h x hx y _ hxy
    obtain ⟨S,hS,hxS,hErase⟩ := h x hx
    by_cases hyS : y ∈ S
    · exact ⟨S.erase x, hErase, Or.inr ⟨Finset.mem_erase.mpr ⟨hxy.symm,hyS⟩, by simp⟩⟩
    · exact ⟨S,hS,Or.inl ⟨hxS,hyS⟩⟩
  · unfold sample
    decide +kernel
  · unfold separating ground sample
    decide +kernel
  · unfold minimal ground sample
    decide +kernel