import OMAStatements.S_arxiv_2502_18575
import Mathlib

open OMA.S_arxiv_2502_18575


theorem X_main : ∀ s : ℚ,
    let q := s ^ 2
    let H₂ := Matrix.diagonal ![1, q, q, q ^ 2]
    let H₃ := Matrix.diagonal ![1, q, q ^ 2, q, q ^ 2, q ^ 3, q ^ 2, q ^ 3, q ^ 4]
    q * Matrix.trace (H₂ * fundamentalGenerator s ^ 3) / (1 + q) =
        q + q ^ 3 - q ^ 4 ∧
      q ^ 2 * Matrix.trace (H₃ * adjointGenerator s ^ 3) / (1 + q + q ^ 2) =
        q ^ 2 * (1 + q ^ 3 - q ^ 5 + q ^ 6 - q ^ 7 - q ^ 8 + q ^ 9) := by
  intro s
  simp only
  have h1 : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
  have h2 : (1 + s ^ 2 + (s ^ 2) ^ 2 : ℚ) ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff h1]
    simp only [pow_succ, pow_zero, one_mul, Matrix.trace, Matrix.diag, fundamentalGenerator]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]
    ring
  · rw [div_eq_iff h2]
    simp only [pow_succ, pow_zero, one_mul, Matrix.trace, Matrix.diag, adjointGenerator]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]
    ring


theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := X_main
