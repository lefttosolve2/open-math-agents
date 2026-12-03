import OMAStatements.S_arxiv_2207_08423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  unfold OMA.S_arxiv_2207_08423.kernel OMA.S_arxiv_2207_08423.legendre
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hh' : h ≠ 0 := ne_of_gt hh
  have e1 : 1 - (h - a) / (2 * h) = (h + a) / (2 * h) := by field_simp; ring
  have e2 : 1 - (h + b) / (2 * h) = (h - b) / (2 * h) := by field_simp; ring
  rw [e1, e2]
  have s1 := Polynomial.shiftedLegendre_eval_symm k (1 - (h - b) / (2 * h))
  have s2 := Polynomial.shiftedLegendre_eval_symm k (1 - (h + a) / (2 * h))
  rw [sub_sub_cancel] at s1 s2
  rw [s1, s2]
  have hsq : ((-1:ℝ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  generalize Polynomial.aeval ((h + a) / (2 * h)) (Polynomial.shiftedLegendre k) = Y
  generalize Polynomial.aeval ((h - b) / (2 * h)) (Polynomial.shiftedLegendre k) = X
  linear_combination (-(2 * (k:ℝ) + 1) * X * Y) * hsq
