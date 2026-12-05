import OMAStatements.S_arxiv_2409_06655
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2409.06655`: Score changes in the Hurwitz correlator algorithm

Decompose `pairSum (l ++ r)` into `pairSum l + pairSum r` plus the cross-sum of brackets
between elements of `l` and elements of `r`.

1. Because `bracket` is bilinear, merging adjacent entries `x, y` into `x + y` preserves the
   cross-brackets with both `l` and `r` as well as the sum of second coordinates, while
   removing the internal term `bracket x y`; adding `bracket x y` to `k` keeps `score` fixed.
2. Swapping `x` and `y` leaves the second-coordinate sum and all cross-brackets with `l` and `r`
   unchanged, and replaces `bracket x y` by `bracket y x = -bracket x y`, lowering `score` by
   `2 * bracket x y`. Under the sign assumptions on `x` and `y`, `t = bracket x y > 0`.
-/

namespace OMA.S_arxiv_2409_06655.ProofAux

open OMA.S_arxiv_2409_06655 (bracket pairSum score)

private lemma bracket_add_left (x y z : ℤ × ℤ) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

private lemma bracket_add_right (x y z : ℤ × ℤ) :
    bracket x (y + z) = bracket x y + bracket x z := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

private lemma bracket_swap (x y : ℤ × ℤ) : bracket y x = -bracket x y := by
  simp only [bracket]
  ring

private lemma sum_map_bracket_add_left (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, bracket_add_left, ih]
    ring

private lemma pairSum_append (l r : List (ℤ × ℤ)) :
    pairSum (l ++ r) =
      pairSum l + pairSum r + (l.map fun a => (r.map (bracket a)).sum).sum := by
  induction l with
  | nil => simp [pairSum]
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_map_bracket_cons_add (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (l.map fun a => (((x + y) :: r).map (bracket a)).sum).sum =
      (l.map fun a => ((x :: y :: r).map (bracket a)).sum).sum := by
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [List.map_cons, List.sum_cons, bracket_add_right]
  ring

private lemma sum_map_bracket_cons_swap (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (l.map fun a => ((y :: x :: r).map (bracket a)).sum).sum =
      (l.map fun a => ((x :: y :: r).map (bracket a)).sum).sum := by
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [List.map_cons, List.sum_cons]
  ring

private lemma main_proof : ∀ (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
    0 < x.1 → 0 < x.2 → y.1 ≤ 0 → 0 ≤ y.2 → (0 ≤ y.1 → 0 < y.2) →
    score (k + bracket x y) (l ++ (x + y) :: r) = score k (l ++ x :: y :: r) ∧
    ∃ t : ℤ, 0 < t ∧
      score k (l ++ y :: x :: r) = score k (l ++ x :: y :: r) - 2 * t := by
  intro k l r x y hx1 hx2 hy1 hy2 hypos
  constructor
  · rw [score, score, pairSum_append, pairSum_append, sum_map_bracket_cons_add]
    simp only [pairSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      Prod.snd_add, sum_map_bracket_add_left]
    ring
  · refine ⟨bracket x y, ?_, ?_⟩
    · simp only [bracket]
      rcases lt_or_eq_of_le hy1 with hy1lt | hy1eq
      · have h1 : 0 ≤ x.1 * y.2 := mul_nonneg hx1.le hy2
        have h2 : 0 < -(y.1 * x.2) := by
          rw [← neg_mul]
          exact mul_pos (neg_pos.2 hy1lt) hx2
        linarith
      · have hy2pos : 0 < y.2 := hypos (le_of_eq hy1eq.symm)
        rw [hy1eq, zero_mul, sub_zero]
        exact mul_pos hx1 hy2pos
    · rw [score, score, pairSum_append, pairSum_append, sum_map_bracket_cons_swap]
      simp only [pairSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [bracket_swap y x]
      ring

end OMA.S_arxiv_2409_06655.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main :=
  OMA.S_arxiv_2409_06655.ProofAux.main_proof
