import OMAReductions.R_oeis_a283929_R1

-- Credit: @dogaozden

open OMA.S_oeis_a283929 in
theorem OMA.R_oeis_a283929_R1.H1_holds : OMA.R_oeis_a283929_R1.H1 := by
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
  · intro _; exact ⟨5, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 3, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 5, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 5, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨61, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 7, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 3, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 43, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 43, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 47, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 47, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 5, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 47, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 5, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 3, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 5, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, 2, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 59, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 43, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 67, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 7, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 67, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 3, 43, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨61, 2, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 71, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 11, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 5, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 11, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨61, 2, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 7, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 83, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 7, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 7, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 3, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 83, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 7, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 59, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, 2, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 11, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 11, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨59, 2, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 11, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 97, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 11, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 97, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 11, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 97, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 5, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨61, 2, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 101, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 101, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 103, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 103, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 11, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 103, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 11, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 101, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 71, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 107, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 107, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 109, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 109, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 13, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 109, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 13, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 107, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 13, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 13, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 13, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 109, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 3, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨107, 2, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, 2, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, 2, 109, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨31, 2, 109, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 13, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨73, 2, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 83, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨59, 2, 97, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, 2, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 11, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 127, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 11, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 127, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 11, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 127, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨61, 2, 101, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 131, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 7, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 131, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 131, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 127, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 131, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 3, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 131, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 5, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 137, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 3, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 137, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 3, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 139, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 5, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 2, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 3, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, 2, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, 3, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 137, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, 7, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, 2, 139, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 7, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, 2, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 7, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, 2, 137, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 97, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, 2, 139, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 3, 97, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, 2, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 5, 59, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨73, 2, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨5, 5, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
