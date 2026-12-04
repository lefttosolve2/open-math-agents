import OMAStatements.S_arxiv_2409_06655

open OMA.S_arxiv_2409_06655

namespace OMA.X_arxiv_2409_06655

lemma brackets (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x+y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => simp
  | cons a r ih => simp [ih, bracket]; ring

lemma pairs (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    pairSum (l ++ x :: y :: r) = pairSum (l ++ (x+y) :: r) + bracket x y := by
  induction l with
  | nil => simp [pairSum, brackets]; ring
  | cons a l ih =>
    simp [pairSum, ih, List.map_append, List.sum_append, bracket]
    ring

end OMA.X_arxiv_2409_06655

open OMA.X_arxiv_2409_06655

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx₁ hx₂ hy₁ hy₂ hy
  have hpos : 0 < bracket x y := by
    unfold bracket
    by_cases h : 0 ≤ y.1
    · have e : y.1 = 0 := le_antisymm hy₁ h
      rw [e, zero_mul, sub_zero]
      exact mul_pos hx₁ (hy h)
    · exact sub_pos.mpr ((mul_neg_of_neg_of_pos (lt_of_not_ge h) hx₂).trans_le (mul_nonneg hx₁.le hy₂))
  refine ⟨?_, bracket x y, hpos, ?_⟩
  · simp [score, pairs, List.map_append, List.sum_append]
    ring
  · simp [score, pairs, List.map_append, List.sum_append, add_comm y x, bracket]
    ring
