import OMAStatements.S_arxiv_2608_28782
import Mathlib

open OMA.S_arxiv_2608_28782 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28782.main := by
  intro F h n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp [h 0]; ring
    | (k+2), ih =>
      rw [h (k+1), ih (k+1) (by omega), ih k (by omega)]
      simp only [Nat.fib_add_two, Nat.cast_add]; ring
