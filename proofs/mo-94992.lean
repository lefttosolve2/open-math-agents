import OMAStatements.S_mo_94992
import Mathlib

open OMA.S_mo_94992

/-!
True, by induction on the list. The sublists of `a :: xs` are the sublists of `xs` followed by
those sublists with `a` put in front, so the number with sum `z` is the number of sublists of `xs`
with sum `z` plus the number with sum `z - a`, which is exactly the table update.
-/

theorem OMA.solution : type_of% @OMA.S_mo_94992.main := by
  intro xs
  induction xs with
  | nil =>
    intro target
    by_cases h : target = 0
    · subst h; simp [subsetSumTable]
    · simp [subsetSumTable, Ne.symm h, h]
  | cons a xs ih =>
    intro target
    rw [subsetSumTable, Finsupp.onFinset_apply, ih, ih, List.sublists'_cons, List.countP_append,
      List.countP_map]
    congr 1
    apply List.countP_congr
    intro ys _
    simp only [Function.comp, List.sum_cons, decide_eq_true_eq]
    constructor
    · intro h
      exact decide_eq_true (by linarith)
    · intro h
      have := of_decide_eq_true h
      linarith
