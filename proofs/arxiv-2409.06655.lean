import OMAStatements.S_arxiv_2409_06655

namespace OMA.P_arxiv_2409_06655

open OMA.S_arxiv_2409_06655

private lemma bracket_add_left (a b c : ℤ × ℤ) : bracket (a + b) c = bracket a c + bracket b c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

private lemma bracket_add_right (a b c : ℤ × ℤ) : bracket a (b + c) = bracket a b + bracket a c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

private lemma bracket_antisymm (a b : ℤ × ℤ) : bracket b a = -bracket a b := by
  simp only [bracket]; ring

private lemma pairSum_append_merge (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ (x + y) :: r) + bracket x y = pairSum (l ++ x :: y :: r) := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons]
    have hmap : (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
      induction r with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons, bracket_add_left, ih]
        ring
    rw [hmap]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, bracket_add_right]
    linarith

private lemma pairSum_append_swap (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, bracket_antisymm x y]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    linarith

theorem solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hypos
  constructor
  · simp only [score, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Prod.snd_add]
    linarith [pairSum_append_merge l r x y]
  · refine ⟨bracket x y, ?_, ?_⟩
    · simp only [bracket]
      by_cases h0 : 0 ≤ y.1
      · have hy2pos : 0 < y.2 := hypos h0
        have hy10 : y.1 = 0 := le_antisymm hy1 h0
        rw [hy10]; nlinarith
      · have hy1neg : y.1 < 0 := lt_of_not_ge h0
        nlinarith
    · simp only [score, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith [pairSum_append_swap l r x y]

end OMA.P_arxiv_2409_06655

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main :=
  OMA.P_arxiv_2409_06655.solution
