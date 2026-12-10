import OMAStatements.S_mo_380192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hj
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hj
  refine ⟨a ^ j * m, ?_⟩
  have hpos : (j.factorial : ℚ) ≠ 0 := by
    have := Nat.factorial_pos j
    positivity
  rw [hm]
  push_cast
  field_simp
