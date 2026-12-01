import OMAReductions.R_oeis_a108393_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a108393_R1.H1 := by
  intro p hp hpr hS
  interval_cases p
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · simp at hS
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · simp at hS
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · simp at hS
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · norm_num at hpr
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hpr
