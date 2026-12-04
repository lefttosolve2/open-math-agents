import OMAStatements.S_arxiv_1902_10378
import Mathlib

open OMA.S_arxiv_1902_10378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint _ T
  classical
  have key : ∀ s, colorCount T s =
      (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = s).card := by
    intro s
    unfold colorCount
    rw [Finset.card_eq_sum_card_fiberwise (f := T.boundary) (t := Finset.univ) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
  rw [key, key]
  apply Finset.card_bij' (fun e _ => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2))
    (fun e _ => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2)) <;> simp
