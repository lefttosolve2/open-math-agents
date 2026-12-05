import OMAStatements.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial h
  refine ⟨a^j * d, ?_⟩
  have hdq : (k.factorial : ℚ) = (j.factorial : ℚ) * d := by exact_mod_cast hd
  rw [hdq]
  have hn : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  push_cast
  ring