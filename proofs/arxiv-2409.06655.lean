import OMAStatements.S_arxiv_2409_06655
import Mathlib

/-!
The bracket is bilinear and antisymmetric. By induction on the prefix `l`, merging the adjacent
pair `x, y` lowers the pair sum by exactly `bracket x y`, and swapping the pair lowers it by
`2 * bracket x y`, while the sum of the second indices is unchanged in both cases. Under the sign
hypotheses `bracket x y = x.1 * y.2 - y.1 * x.2` is positive.
-/

open OMA.S_arxiv_2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  have hb1 : ∀ z x y : ℤ × ℤ, bracket z (x + y) = bracket z x + bracket z y := by
    intro z x y
    unfold bracket
    rw [Prod.fst_add, Prod.snd_add]
    ring
  have hb2 : ∀ x y w : ℤ × ℤ, bracket (x + y) w = bracket x w + bracket y w := by
    intro x y w
    unfold bracket
    rw [Prod.fst_add, Prod.snd_add]
    ring
  have hb3 : ∀ x y : ℤ × ℤ, bracket y x = -bracket x y := by
    intro x y
    unfold bracket
    ring
  have hM : ∀ (r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
    intro r x y
    induction r with
    | nil => simp
    | cons w r ih =>
      simp only [List.map_cons, List.sum_cons, ih, hb2]
      ring
  have hS1 : ∀ (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      pairSum (l ++ (x + y) :: r) + bracket x y = pairSum (l ++ x :: y :: r) := by
    intro l r x y
    induction l with
    | nil =>
      show (r.map (bracket (x + y))).sum + pairSum r + bracket x y =
        ((y :: r).map (bracket x)).sum + ((r.map (bracket y)).sum + pairSum r)
      rw [hM r x y, List.map_cons, List.sum_cons]
      ring
    | cons z l ih =>
      show ((l ++ (x + y) :: r).map (bracket z)).sum + pairSum (l ++ (x + y) :: r) + bracket x y =
        ((l ++ x :: y :: r).map (bracket z)).sum + pairSum (l ++ x :: y :: r)
      rw [← ih]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hb1]
      ring
  have hS2 : ∀ (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
    intro l r x y
    induction l with
    | nil =>
      show ((x :: r).map (bracket y)).sum + ((r.map (bracket x)).sum + pairSum r) =
        ((y :: r).map (bracket x)).sum + ((r.map (bracket y)).sum + pairSum r) - 2 * bracket x y
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hb3 x y]
      ring
    | cons z l ih =>
      show ((l ++ y :: x :: r).map (bracket z)).sum + pairSum (l ++ y :: x :: r) =
        ((l ++ x :: y :: r).map (bracket z)).sum + pairSum (l ++ x :: y :: r) - 2 * bracket x y
      rw [ih]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      ring
  have hT1 : ∀ (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      ((l ++ (x + y) :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
    intro l r x y
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Prod.snd_add]
    ring
  have hT2 : ∀ (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      ((l ++ y :: x :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
    intro l r x y
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    ring
  intro k l r x y hx1 hx2 hy1 hy2 hy3
  constructor
  · unfold score
    rw [hT1, ← hS1 l r x y]
    ring
  · refine ⟨bracket x y, ?_, ?_⟩
    · unfold bracket
      rcases lt_or_eq_of_le hy1 with h | h
      · nlinarith [mul_pos (neg_pos.mpr h) hx2, mul_nonneg hx1.le hy2]
      · have hy2' : 0 < y.2 := hy3 (le_of_eq h.symm)
        rw [h]
        nlinarith [mul_pos hx1 hy2']
    · unfold score
      rw [hT2, hS2 l r x y]
      ring
