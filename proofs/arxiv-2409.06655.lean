import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @jwangbosgen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_arxiv_2409_06655

open OMA.S_arxiv_2409_06655

theorem bracket_add_left (x y a : ℤ × ℤ) :
    bracket (x + y) a = bracket x a + bracket y a := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

theorem bracket_add_right (a x y : ℤ × ℤ) :
    bracket a (x + y) = bracket a x + bracket a y := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

theorem bracket_swap (x y : ℤ × ℤ) : bracket y x = -bracket x y := by
  simp only [bracket]; ring

theorem sum_bracket_add_left (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, ih, bracket_add_left]; ring

theorem pairSum_merge (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    ∀ l : List (ℤ × ℤ),
      pairSum (l ++ x :: y :: r) = pairSum (l ++ (x + y) :: r) + bracket x y := by
  intro l
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, sum_bracket_add_left]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, ih, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, bracket_add_right]
    ring

theorem pairSum_swap (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    ∀ l : List (ℤ × ℤ),
      pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  intro l
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, bracket_swap y x]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, ih, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    ring

end OMA.P_arxiv_2409_06655

open OMA.S_arxiv_2409_06655 OMA.P_arxiv_2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · simp only [score, pairSum_merge x y r l, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, Prod.snd_add]
    ring
  · simp only [bracket]
    rcases lt_or_eq_of_le hy1 with h | h
    · have h1 : 0 ≤ x.1 * y.2 := mul_nonneg hx1.le hy2
      have h2 : 0 < -y.1 * x.2 := mul_pos (by linarith) hx2
      linarith
    · have h1 : 0 < x.1 * y.2 := mul_pos hx1 (hy (le_of_eq h.symm))
      rw [h]; simpa using h1
  · simp only [score, pairSum_swap x y r l, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    ring
