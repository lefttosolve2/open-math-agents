import OMAReductions.R_oeis_a095224_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hn
  interval_cases n
  · refine ⟨1, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨8, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨15, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨20, ?_, ?_, ?_⟩ <;> decide +kernel
