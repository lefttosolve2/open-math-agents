import OMAReductions.R_oeis_a155860_R1

-- Credit: @dogaozden

open OMA.S_oeis_a155860 in
theorem OMA.R_oeis_a155860_R1.H1_holds : OMA.R_oeis_a155860_R1.H1 := by
  intro m hm
  interval_cases m
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨17, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨23, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨29, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨31, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨29, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨37, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨37, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨41, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨43, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨43, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨53, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨37, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨37, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨59, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨61, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨59, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨67, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨67, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨71, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨73, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨71, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨89, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨73, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨89, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨97, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨97, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨101, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨107, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨131, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨137, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨137, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨151, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨151, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨149, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨71, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨181, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨181, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨181, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨191, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨193, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨197, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨199, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨199, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨197, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨199, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨199, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨191, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨197, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨223, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨223, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨229, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨229, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨233, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨229, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨229, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨239, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨239, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨251, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨257, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨241, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨223, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨223, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨271, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨271, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨269, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨277, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨281, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨283, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨281, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨283, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨283, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
