import OMAReductions.R_oeis_a179892_R1

-- Credit: @dogaozden

open OMA.S_oeis_a179892 in
theorem OMA.R_oeis_a179892_R1.H1_holds : OMA.R_oeis_a179892_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _ _; exact ⟨3, 5, 11, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 13, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 13, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 17, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 19, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 19, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 17, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 19, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 19, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 29, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 31, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 31, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 29, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 31, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 31, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 41, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 41, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 41, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 43, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 59, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 61, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 61, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 59, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 61, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 61, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 71, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 71, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 71, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 19, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 17, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 71, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 73, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 101, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 107, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 107, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 107, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 101, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 107, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 109, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 137, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 139, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 139, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 137, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 139, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 139, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 149, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 149, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 149, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 71, 101, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 71, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 73, 103, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 149, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 151, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 179, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 181, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 181, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 179, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 181, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 181, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 191, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 197, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 197, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 197, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 191, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 197, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 199, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 227, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 229, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 229, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 227, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 229, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 229, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 239, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 239, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 239, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 71, 191, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 71, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 73, 193, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 239, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, 241, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 269, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 271, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 271, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 269, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 271, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 271, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 281, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, 283, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, 283, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 281, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, 283, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, 283, (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), (by norm_num [OMA.S_oeis_a179892.IsTwinPrimeMember]), by norm_num, by norm_num, by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
