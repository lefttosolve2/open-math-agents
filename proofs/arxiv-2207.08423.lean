import OMAStatements.S_arxiv_2207_08423

open OMA.S_arxiv_2207_08423

private lemma reflect (k : ℕ) (x : ℝ) :
    legendre k (1 - x) = (-1 : ℝ) ^ k * legendre k x := by
  simpa only [legendre, sub_sub_cancel] using Polynomial.shiftedLegendre_eval_symm k x

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  have reflected (x : ℝ) : (h - x) / (2 * h) = 1 - (h + x) / (2 * h) := by
    field_simp [hh.ne']
    ring
  rw [reflected a, reflected b]
  unfold kernel
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [reflect, reflect]
  ring
