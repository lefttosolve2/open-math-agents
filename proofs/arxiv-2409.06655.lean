import OMAStatements.S_arxiv_2409_06655
import Mathlib

open OMA.S_arxiv_2409_06655 in
theorem OMA.sumBr (z : ℤ × ℤ) (l : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (l.map (bracket (x + y))).sum = (l.map (bracket x)).sum + (l.map (bracket y)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [bracket, Prod.fst_add, Prod.snd_add]
    ring

open OMA.S_arxiv_2409_06655 in
theorem OMA.mergeL (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ x :: y :: r) = pairSum (l ++ (x + y) :: r) + bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, OMA.sumBr x r x y]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    simp only [bracket, Prod.fst_add, Prod.snd_add]
    ring

open OMA.S_arxiv_2409_06655 in
theorem OMA.swapL (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons]
    simp only [bracket]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    ring

open OMA.S_arxiv_2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · simp only [score, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      Prod.snd_add, OMA.mergeL l r x y]
    ring
  · unfold bracket
    rcases lt_or_eq_of_le hy1 with h | h
    · nlinarith
    · have := hy (le_of_eq h.symm)
      rw [h]; nlinarith
  · simp only [score, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      OMA.swapL l r x y]
    ring
