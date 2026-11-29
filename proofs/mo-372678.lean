import OMAStatements.S_mo_372678
import Mathlib

open OMA.S_mo_372678

theorem OMA.solution : type_of% @OMA.S_mo_372678.main := by
  intro m hm n hn
  simp only [Finset.mem_Icc] at hm hn
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hn1, hn2⟩ := hn
  interval_cases m <;> interval_cases n <;> decide +kernel
