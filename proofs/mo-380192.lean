import OMAStatements.S_mo_380192
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨a ^ j * (m : ℤ), ?_⟩
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have : (k.factorial : ℚ) = j.factorial * m := by exact_mod_cast hm
  rw [this]; push_cast; field_simp
