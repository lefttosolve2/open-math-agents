import OMAStatements.S_mo_70548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  unfold OMA.S_mo_70548.a
  interval_cases n <;> decide +kernel
