import OMAStatements.S_arxiv_2207_08423
import Mathlib

open OMA.S_arxiv_2207_08423

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  unfold kernel
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold legendre
  have hh' : h ≠ 0 := hh.ne'
  have h1 : 1 - (h - a) / (2 * h) = (h + a) / (2 * h) := by field_simp; ring
  have h2 : 1 - (h + b) / (2 * h) = (h - b) / (2 * h) := by field_simp; ring
  have h3 : 1 - (h - b) / (2 * h) = (h + b) / (2 * h) := by field_simp; ring
  have h4 : 1 - (h + a) / (2 * h) = (h - a) / (2 * h) := by field_simp; ring
  rw [h1, h2, h3, h4]
  have hs1 := Polynomial.shiftedLegendre_eval_symm k ((h + a) / (2 * h))
  have hs2 := Polynomial.shiftedLegendre_eval_symm k ((h - b) / (2 * h))
  rw [h4] at hs1
  rw [h3] at hs2
  rw [hs1, hs2]
  have hsign : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (2 * (k : ℝ) + 1) *
    Polynomial.aeval ((h - a) / (2 * h)) (Polynomial.shiftedLegendre k) *
    Polynomial.aeval ((h + b) / (2 * h)) (Polynomial.shiftedLegendre k) * hsign
