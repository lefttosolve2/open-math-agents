import OMAStatements.S_mo_70548
import Mathlib

open OMA.S_mo_70548 in
theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> unfold a <;> decide +kernel
