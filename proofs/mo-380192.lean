import OMAStatements.S_mo_380192

open OMA.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨(c : ℤ) * a ^ j, ?_⟩
  rw [hc]
  push_cast
  have hj : (j.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hj] <;> ring
