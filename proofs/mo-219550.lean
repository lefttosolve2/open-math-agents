import OMAStatements.S_mo_219550

-- Proof against a statement another account has sent (pull request 151804); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219550.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d hd h5 h7
  have h3 : d % 3 = 0 := by
    by_contra hne
    have : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with h | h
    · have hdvd : 3 ∣ 5 + d := by omega
      rcases h5.eq_one_or_self_of_dvd 3 hdvd with h' | h' <;> omega
    · have hdvd : 3 ∣ 7 + d := by omega
      rcases h7.eq_one_or_self_of_dvd 3 hdvd with h' | h' <;> omega
  obtain ⟨k, hk⟩ := hd
  omega
