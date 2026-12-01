import OMAStatements.S_mo_321862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha b hb h
  simp only [Set.mem_Icc] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only at h
  interval_cases a <;> interval_cases b <;> omega
