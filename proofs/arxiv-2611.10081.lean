import OMAStatements.S_arxiv_2611_10081
import Mathlib

open OMA.S_arxiv_2611_10081 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_10081.main := by
  intro P l hl hp
  clear hp
  induction P with
  | nil =>
    simp only [List.nil_append, pierceValue]
    have h1 : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h2 : (l : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ l := by exact_mod_cast hl
      linarith
    have h3 : (l : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ l := by exact_mod_cast hl
      linarith
    rw [h1]; field_simp; ring
  | cons d ds ih =>
    simp only [List.cons_append, pierceValue, ih]
