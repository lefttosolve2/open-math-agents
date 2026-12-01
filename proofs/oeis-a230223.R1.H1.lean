import OMAReductions.R_oeis_a230223_R1

-- Credit: @dogaozden

open OMA.S_oeis_a230223 in
theorem OMA.R_oeis_a230223_R1.H1_holds : OMA.R_oeis_a230223_R1.H1 := by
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
  · intro _ _; exact ⟨7, 7, 11, 11, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 17, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 19, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 17, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 19, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 17, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 17, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 19, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 31, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 19, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 31, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 31, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 31, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 31, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 31, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 37, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, 31, 37, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 47, 47, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 59, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 19, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 17, 19, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 37, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 11, 17, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 17, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 19, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, 37, 79, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 37, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 19, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 59, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 17, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 79, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 59, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 31, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 79, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 59, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 47, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 37, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 47, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 59, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, 31, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 107, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 59, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 107, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 59, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 59, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 107, 107, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 59, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 59, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 79, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 19, 59, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 79, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 7, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 107, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 11, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 107, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 11, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 17, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 19, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 17, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 19, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, 79, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 17, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 107, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 31, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 131, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 107, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 37, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 107, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 37, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 131, 131, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 17, 107, 157, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 47, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 19, 37, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 47, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 7, 131, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, 31, 229, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
  · intro _ h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 11, 131, 151, (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), (by unfold OMA.S_oeis_a230223.IsTerm; norm_num), by norm_num⟩
