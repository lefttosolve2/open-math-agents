import OMAReductions.R_oeis_a073316_R1

-- Credit: @dogaozden

open OMA.S_oeis_a073316 in
theorem OMA.R_oeis_a073316_R1.H1_holds : OMA.R_oeis_a073316_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ j hj1 hj2
    interval_cases j
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
