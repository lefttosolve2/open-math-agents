import OMAStatements.S_mo_380192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨a ^ j * c, ?_⟩
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [hc]
  push_cast
  field_simp
