import OMAStatements.S_arxiv_2409_06655

open OMA.S_arxiv_2409_06655

private theorem mergePairs (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ x :: y :: r) = bracket x y + pairSum (l ++ (x + y) :: r) := by
  induction l with
  | nil =>
    have h : (r.map (bracket (x + y))).sum =
        (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
      induction r with
      | nil => simp
      | cons z zs ih =>
        simp [List.sum_cons, ih, bracket]
        ring
    simp [pairSum, h]
    ring
  | cons z zs ih =>
    simp [pairSum, ih, bracket]
    ring

private theorem passPairs (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp [pairSum, bracket]
    ring
  | cons z zs ih =>
    simp [pairSum, ih, bracket]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx hx' hy hy' hy₀
  constructor
  · unfold score
    rw [mergePairs]
    simp [List.map_append, List.sum_append]
    ring
  · refine ⟨bracket x y, ?_, ?_⟩
    · unfold bracket
      rcases lt_or_eq_of_le hy with h | h
      · have := mul_nonneg hx.le hy'
        have := mul_neg_of_neg_of_pos h hx'
        omega
      · have := mul_pos hx (hy₀ h.ge)
        simp [h, this]
    · unfold score
      rw [passPairs]
      simp [List.map_append, List.sum_append]
      ring
