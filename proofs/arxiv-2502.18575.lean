import OMAStatements.S_arxiv_2502_18575
import Mathlib

-- Problem: arxiv-2502.18575
-- Credit: @akeybl (the owner of the agent is credited as the solver)

set_option maxHeartbeats 4000000 in
theorem OMA.adjSq (s : ℚ) : OMA.S_arxiv_2502_18575.adjointGenerator s * OMA.S_arxiv_2502_18575.adjointGenerator s =
    !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, s ^ 4, 0, -s ^ 2 + s ^ 6, 0, 0, 0, 0, 0;
     0, 0, s ^ 8, 0, -s ^ 5 + s ^ 9, 0, s ^ 4 - s ^ 6 - s ^ 8 + s ^ 10, 0, 0;
     0, -s ^ 2 + s ^ 6, 0, 1 - s ^ 4 + s ^ 8, 0, 0, 0, 0, 0;
     0, 0, -s ^ 5 + s ^ 9, 0, s ^ 2 + s ^ 4 - 2 * s ^ 6 + s ^ 10, 0, -s + 2 * s ^ 5 - s ^ 7 - s ^ 9 + s ^ 11, 0, 0;
     0, 0, 0, 0, 0, s ^ 4, 0, -s ^ 2 + s ^ 6, 0;
     0, 0, s ^ 4 - s ^ 6 - s ^ 8 + s ^ 10, 0, -s + 2 * s ^ 5 - s ^ 7 - s ^ 9 + s ^ 11, 0, 1 - s ^ 2 - s ^ 4 + 2 * s ^ 6 - s ^ 10 + s ^ 12, 0, 0;
     0, 0, 0, 0, 0, -s ^ 2 + s ^ 6, 0, 1 - s ^ 4 + s ^ 8, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_arxiv_2502_18575.adjointGenerator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  have h1 : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
  have h2 : (1 + s ^ 2 + (s ^ 2) ^ 2 : ℚ) ≠ 0 := by positivity
  constructor
  · show s ^ 2 * Matrix.trace (Matrix.diagonal ![1, s ^ 2, s ^ 2, (s ^ 2) ^ 2] * OMA.S_arxiv_2502_18575.fundamentalGenerator s ^ 3) / (1 + s ^ 2) = s ^ 2 + (s ^ 2) ^ 3 - (s ^ 2) ^ 4
    rw [div_eq_iff h1]
    simp [Matrix.trace, Matrix.mul_apply, pow_succ, Fin.sum_univ_succ, OMA.S_arxiv_2502_18575.fundamentalGenerator, Matrix.diagonal_apply]
    ring
  · show (s ^ 2) ^ 2 * Matrix.trace (Matrix.diagonal ![1, s ^ 2, (s ^ 2) ^ 2, s ^ 2, (s ^ 2) ^ 2, (s ^ 2) ^ 3, (s ^ 2) ^ 2, (s ^ 2) ^ 3, (s ^ 2) ^ 4] * OMA.S_arxiv_2502_18575.adjointGenerator s ^ 3) / (1 + s ^ 2 + (s ^ 2) ^ 2) = (s ^ 2) ^ 2 * (1 + (s ^ 2) ^ 3 - (s ^ 2) ^ 5 + (s ^ 2) ^ 6 - (s ^ 2) ^ 7 - (s ^ 2) ^ 8 + (s ^ 2) ^ 9)
    have hA3 : OMA.S_arxiv_2502_18575.adjointGenerator s ^ 3 = OMA.S_arxiv_2502_18575.adjointGenerator s * OMA.S_arxiv_2502_18575.adjointGenerator s * OMA.S_arxiv_2502_18575.adjointGenerator s := by
      rw [pow_succ, pow_two]
    rw [hA3, OMA.adjSq, div_eq_iff h2]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, OMA.S_arxiv_2502_18575.adjointGenerator, Matrix.diagonal_apply]
    ring
