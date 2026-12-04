import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by simpa using hf 1
  have h4 : f 4 = f 1 := by
    rw [← h2]; have h := hf 2; rwa [show (2:ZMod 5) * 2 = 4 from by decide] at h
  have h3 : f 3 = f 1 := by
    rw [← h4]; have h := hf 4; rwa [show (2:ZMod 5) * 4 = 3 from by decide] at h
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3
  · exact h4
