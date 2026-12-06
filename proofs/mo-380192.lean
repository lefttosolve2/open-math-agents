import OMAStatements.S_mo_380192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j h
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [hm]
  push_cast
  field_simp
