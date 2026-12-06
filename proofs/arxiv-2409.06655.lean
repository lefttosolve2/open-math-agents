import OMAStatements.S_arxiv_2409_06655

-- Problem: structure of Hurwitz numbers (score wall-crossing, arXiv:2409.06655 Lemma 3.8)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)

namespace HN2409
open OMA.S_arxiv_2409_06655

/-- Sum of brackets over all ordered pairs from two lists. -/
abbrev xsum (a b : List (ℤ × ℤ)) : ℤ := (a.map (fun u => (b.map (bracket u)).sum)).sum

lemma bracket_add_left (x y z : ℤ × ℤ) : bracket (x + y) z = bracket x z + bracket y z := by
  cases x; cases y; cases z; simp [bracket]; ring

lemma bracket_add_right (x y z : ℤ × ℤ) : bracket z (x + y) = bracket z x + bracket z y := by
  cases x; cases y; cases z; simp [bracket]; ring

lemma bracket_swap (x y : ℤ × ℤ) : bracket y x = -bracket x y := by
  cases x; cases y; simp [bracket]

lemma sum_map_add (r : List (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ) :
    (r.map (fun v => f v + g v)).sum = (r.map f).sum + (r.map g).sum := by
  induction r with
  | nil => rfl
  | cons v t ih => simp [List.map_cons, List.sum_cons, ih]; ring

lemma pairSum_append (a b : List (ℤ × ℤ)) :
    pairSum (a ++ b) = pairSum a + pairSum b + xsum a b := by
  induction a with
  | nil => simp [pairSum, xsum]
  | cons u a ih =>
    rw [List.cons_append]
    have e1 : pairSum (u :: (a ++ b)) = ((a ++ b).map (bracket u)).sum + pairSum (a ++ b) := rfl
    have e2 : pairSum (u :: a) = (a.map (bracket u)).sum + pairSum a := rfl
    have e3 : xsum (u :: a) b = (b.map (bracket u)).sum + xsum a b := rfl
    rw [e1, List.map_append, List.sum_append, ih, e2, e3]
    ring

lemma map_sum_merge (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  rw [show bracket (x + y) = fun v => bracket x v + bracket y v
    from funext (bracket_add_left x y)]
  exact sum_map_add r (bracket x) (bracket y)

lemma pairSum_merge (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    pairSum (x :: y :: r) = pairSum ((x + y) :: r) + bracket x y := by
  have h1 : pairSum (x :: y :: r) = (bracket x y + (r.map (bracket x)).sum) +
      pairSum (y :: r) := rfl
  have h2 : pairSum (y :: r) = (r.map (bracket y)).sum + pairSum r := rfl
  have h3 : pairSum ((x + y) :: r) = (r.map (bracket (x + y))).sum + pairSum r := rfl
  rw [h1, h2, h3, map_sum_merge x y r]
  ring

lemma pairSum_swap (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    pairSum (y :: x :: r) = pairSum (x :: y :: r) - 2 * bracket x y := by
  have h1 : pairSum (y :: x :: r) = (bracket y x + (r.map (bracket y)).sum) +
      pairSum (x :: r) := rfl
  have h2 : pairSum (x :: r) = (r.map (bracket x)).sum + pairSum r := rfl
  have h3 : pairSum ((x + y) :: r) = (r.map (bracket (x + y))).sum + pairSum r := rfl
  rw [h1, h2, pairSum_merge x y r, bracket_swap x y, h3, map_sum_merge x y r]
  ring

lemma xsum_merge (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) : xsum l ((x + y) :: r) = xsum l (x :: y :: r) := by
  have key (u : ℤ × ℤ) :
      (((x + y) :: r).map (bracket u)).sum = ((x :: y :: r).map (bracket u)).sum := by
    simp only [List.map_cons, List.sum_cons, bracket_add_right]
    ring
  exact congrArg List.sum (congrArg (List.map · l) (funext key))

lemma xsum_swap (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) : xsum l (y :: x :: r) = xsum l (x :: y :: r) := by
  have key (u : ℤ × ℤ) :
      ((y :: x :: r).map (bracket u)).sum = ((x :: y :: r).map (bracket u)).sum := by
    simp only [List.map_cons, List.sum_cons]
    ring
  exact congrArg List.sum (congrArg (List.map · l) (funext key))

lemma snd_merge (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (((x + y) :: r).map Prod.snd).sum = ((x :: y :: r).map Prod.snd).sum := by
  simp only [List.map_cons, List.sum_cons, Prod.snd_add]
  ring

lemma snd_swap (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    ((y :: x :: r).map Prod.snd).sum = ((x :: y :: r).map Prod.snd).sum := by
  simp only [List.map_cons, List.sum_cons]
  ring

lemma score_merge (k : ℤ) (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    score (k + bracket x y) ((x + y) :: r) = score k (x :: y :: r) := by
  unfold score
  rw [pairSum_merge x y r, snd_merge x y r]
  ring

lemma score_swap (k : ℤ) (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    score k (y :: x :: r) = score k (x :: y :: r) - 2 * bracket x y := by
  unfold score
  rw [pairSum_swap x y r, snd_swap x y r]
  ring

lemma score_append (K : ℤ) (a m : List (ℤ × ℤ)) :
    score K (a ++ m) = score K m - (a.map Prod.snd).sum + pairSum a + xsum a m := by
  unfold score
  rw [pairSum_append]
  show K - ((a ++ m).map Prod.snd).sum + (pairSum a + pairSum m + xsum a m) = _
  rw [List.map_append, List.sum_append]
  ring

lemma bracket_pos (x y : ℤ × ℤ) (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : y.1 ≤ 0)
    (hy2 : 0 ≤ y.2) (hlast : 0 ≤ y.1 → 0 < y.2) : 0 < bracket x y := by
  show 0 < x.1 * y.2 - y.1 * x.2
  by_cases hy : 0 ≤ y.1
  · have hy2' : 0 < y.2 := hlast hy
    have hy0 : y.1 = 0 := by linarith
    nlinarith [mul_pos hx1 hy2', hy0]
  · have hy1' : y.1 < 0 := by linarith
    nlinarith [mul_nonneg hx1.le hy2, mul_pos (by linarith : (0 : ℤ) < -y.1) hx2]

end HN2409

open OMA.S_arxiv_2409_06655

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hlast
  constructor
  · rw [HN2409.score_append (k + bracket x y) l ((x + y) :: r),
      HN2409.score_merge k x y r, HN2409.xsum_merge l r x y,
      HN2409.score_append k l (x :: y :: r)]
  · refine ⟨bracket x y, HN2409.bracket_pos x y hx1 hx2 hy1 hy2 hlast, ?_⟩
    rw [HN2409.score_append k l (y :: x :: r), HN2409.score_swap k x y r,
      HN2409.xsum_swap l r x y, HN2409.score_append k l (x :: y :: r)]
    ring
