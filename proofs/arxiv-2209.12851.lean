import OMAStatements.S_arxiv_2209_12851
import Mathlib

/-!
Induction on the derivation. The initial list `[1, 1, 1]` has sum `3`. A blow-up replaces two
adjacent entries `a, b` by `a + 1, 1, b + 1`, which adds `3` to the sum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12851.main := by
  intro n squares h
  induction h with
  | initial => rfl
  | blowUp _ ih =>
    simp only [List.sum_append, List.sum_cons] at ih ⊢
    omega
