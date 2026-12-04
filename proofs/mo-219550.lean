import OMAStatements.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨fun d hd h5 h7 => ?_, by norm_num, by norm_num, by norm_num⟩
  have h3 : 3 ∣ d := by
    have : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with h | h | h
    · omega
    · exfalso
      have h' : 3 ∣ 5 + d := by omega
      rcases Nat.Prime.eq_one_or_self_of_dvd h5 3 h' with h'' | h'' <;> omega
    · exfalso
      have h' : 3 ∣ 7 + d := by omega
      rcases Nat.Prime.eq_one_or_self_of_dvd h7 3 h' with h'' | h'' <;> omega
  obtain ⟨k, hk⟩ := hd
  omega
