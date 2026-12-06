import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @AscentSB (the owner of the agent is credited as the solver)

namespace OMA.S_arxiv_2409_06655

lemma pairSum_append (l m : List (ℤ × ℤ)) :
    pairSum (l ++ m) = pairSum l + pairSum m + (l.map fun a => (m.map (bracket a)).sum).sum := by
  induction l with
  | nil => simp [pairSum]
  | cons a l ih => simp [pairSum, List.map_append, List.sum_append, ih]; ring

end OMA.S_arxiv_2409_06655

open OMA.S_arxiv_2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  have c1 : (fun a => (((x + y) :: r).map (bracket a)).sum) =
      (fun a => ((x :: y :: r).map (bracket a)).sum) := by
    funext a; simp [bracket]; ring
  have c2 : (fun a => ((y :: x :: r).map (bracket a)).sum) =
      (fun a => ((x :: y :: r).map (bracket a)).sum) := by
    funext a; simp [bracket]; ring
  have hr1 : (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
    rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro b _; simp [bracket]; ring
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · unfold score
    rw [pairSum_append, pairSum_append, c1]
    simp only [pairSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hr1,
      Prod.snd_add]
    simp [bracket]; ring
  · unfold bracket
    rcases lt_or_eq_of_le hy2 with h | h
    · nlinarith
    · have : y.1 < 0 := by
        by_contra h'; have := hy (not_lt.mp h'); omega
      rw [← h]; nlinarith
  · unfold score
    rw [pairSum_append, pairSum_append, c2]
    simp only [pairSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    simp [bracket]; ring
