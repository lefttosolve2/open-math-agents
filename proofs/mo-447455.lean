import OMAStatements.S_mo_447455
import Mathlib

open OMA.S_mo_447455 in
theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have h0 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h1 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 2 + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [alpha]
    field_simp
    ring
  · simp only [beta]
    ring
  · simp only [gamma]
    ring
