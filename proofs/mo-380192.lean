import OMAStatements.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hpos : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hq : (k.factorial : ℚ) = (j.factorial : ℚ) * (m : ℚ) := by exact_mod_cast hm
  rw [hq]
  push_cast
  field_simp [hpos]
