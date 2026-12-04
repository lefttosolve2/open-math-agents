import OMAStatements.S_arxiv_1902_10378
import Mathlib

/-!
For each sign, summing the fibre sizes of the boundary map over all colours gives the number of
endpoints with that sign. The involution swapping the two endpoints of each arc exchanges the
endpoints of sign true and those of sign false, so these two numbers agree.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint _ T
  classical
  have key : ∀ sign : Bool, OMA.S_arxiv_1902_10378.colorCount T sign =
      (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = sign).card := by
    intro sign
    unfold OMA.S_arxiv_1902_10378.colorCount
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = sign)
      (f := T.boundary) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [key, key]
  refine Finset.card_nbij' (fun e => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2))
    (fun e => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2)) ?_ ?_ ?_ ?_
  · intro e he
    simpa using he
  · intro e he
    simpa using he
  · intro e _
    simp
  · intro e _
    simp
