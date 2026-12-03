import OMAStatements.S_arxiv_2207_08423

open OMA.S_arxiv_2207_08423 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  unfold kernel legendre
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h2 : (2 * h) ≠ 0 := by positivity
  have e1 : 1 - (h - a) / (2 * h) = (h + a) / (2 * h) := by field_simp; ring
  have e2 : 1 - (h + b) / (2 * h) = (h - b) / (2 * h) := by field_simp; ring
  have e3 : 1 - (h - b) / (2 * h) = (h + b) / (2 * h) := by field_simp; ring
  have e4 : 1 - (h + a) / (2 * h) = (h - a) / (2 * h) := by field_simp; ring
  rw [e1, e2, e3, e4, Polynomial.shiftedLegendre_eval_symm k ((h + a) / (2 * h)),
    Polynomial.shiftedLegendre_eval_symm k ((h - b) / (2 * h)), e4, e3]
  have hs : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((2 * (k : ℝ) + 1) *
    (Polynomial.aeval ((h - a) / (2 * h)) (Polynomial.shiftedLegendre k)) *
    (Polynomial.aeval ((h + b) / (2 * h)) (Polynomial.shiftedLegendre k))) * hs
