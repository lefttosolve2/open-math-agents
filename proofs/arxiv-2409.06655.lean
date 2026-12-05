import OMAStatements.S_arxiv_2409_06655
import Mathlib

open OMA.S_arxiv_2409_06655

theorem OMA.aux_map_add (a b : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (a + b))).sum = (r.map (bracket a)).sum + (r.map (bracket b)).sum := by
  induction r with
  | nil => simp
  | cons c r ih =>
    simp only [List.map_cons, List.sum_cons, ih, bracket, Prod.fst_add, Prod.snd_add]
    ring

theorem OMA.aux_merge (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) (l : List (ℤ × ℤ)) :
    pairSum (l ++ (x + y) :: r) + bracket x y = pairSum (l ++ x :: y :: r) := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, OMA.aux_map_add]
    ring
  | cons c l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    have h1 : bracket c (x + y) = bracket c x + bracket c y := by
      simp only [bracket, Prod.fst_add, Prod.snd_add]
      ring
    rw [h1]
    linarith

theorem OMA.aux_swap (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) (l : List (ℤ × ℤ)) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons]
    have h1 : bracket y x = - bracket x y := by
      simp only [bracket]
      ring
    rw [h1]
    ring
  | cons c l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  constructor
  · have h := OMA.aux_merge x y r l
    simp only [score, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Prod.snd_add]
    linarith
  · refine ⟨bracket x y, ?_, ?_⟩
    · simp only [bracket]
      rcases lt_or_eq_of_le hy1 with h | h
      · nlinarith [mul_nonneg hx1.le hy2, mul_pos hx2 (neg_pos.mpr h)]
      · have := hy (le_of_eq h.symm)
        nlinarith [mul_pos hx1 this]
    · have h := OMA.aux_swap x y r l
      simp only [score, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith
