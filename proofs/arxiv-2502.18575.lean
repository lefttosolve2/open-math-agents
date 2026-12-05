import OMAStatements.S_arxiv_2502_18575
import Mathlib

open OMA.S_arxiv_2502_18575

theorem OMA.hB2 (s : ℚ) : fundamentalGenerator s ^ 2 =
    !![1, 0, 0, 0;
     0, s ^ 2, -s + s ^ 3, 0;
     0, -s + s ^ 3, 1 - s ^ 2 + s ^ 4, 0;
     0, 0, 0, 1] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fundamentalGenerator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem OMA.hTrB (s : ℚ) :
    Matrix.trace (Matrix.diagonal ![1, s ^ 2, s ^ 2, (s ^ 2) ^ 2] * fundamentalGenerator s ^ 3) =
      1 + s ^ 2 + s ^ 4 - s ^ 8 := by
  rw [pow_succ (fundamentalGenerator s) 2, OMA.hB2]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_succ,
    fundamentalGenerator]
  ring

theorem OMA.hA2 (s : ℚ) : adjointGenerator s ^ 2 =
    !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, s ^ 4, 0, -s ^ 2 + s ^ 6, 0, 0, 0, 0, 0;
     0, 0, s ^ 8, 0, -s ^ 5 + s ^ 9, 0, s ^ 4 - s ^ 6 - s ^ 8 + s ^ 10, 0, 0;
     0, -s ^ 2 + s ^ 6, 0, 1 - s ^ 4 + s ^ 8, 0, 0, 0, 0, 0;
     0, 0, -s ^ 5 + s ^ 9, 0, s ^ 2 + s ^ 4 - 2 * s ^ 6 + s ^ 10, 0, -s + 2 * s ^ 5 - s ^ 7 - s ^ 9 + s ^ 11, 0, 0;
     0, 0, 0, 0, 0, s ^ 4, 0, -s ^ 2 + s ^ 6, 0;
     0, 0, s ^ 4 - s ^ 6 - s ^ 8 + s ^ 10, 0, -s + 2 * s ^ 5 - s ^ 7 - s ^ 9 + s ^ 11, 0, 1 - s ^ 2 - s ^ 4 + 2 * s ^ 6 - s ^ 10 + s ^ 12, 0, 0;
     0, 0, 0, 0, 0, -s ^ 2 + s ^ 6, 0, 1 - s ^ 4 + s ^ 8, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointGenerator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem OMA.hTrA (s : ℚ) :
    Matrix.trace (Matrix.diagonal ![1, s ^ 2, (s ^ 2) ^ 2, s ^ 2, (s ^ 2) ^ 2, (s ^ 2) ^ 3,
        (s ^ 2) ^ 2, (s ^ 2) ^ 3, (s ^ 2) ^ 4] * adjointGenerator s ^ 3) =
      1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8 - s ^ 14 - s ^ 16 - s ^ 18 + s ^ 22 := by
  rw [pow_succ (adjointGenerator s) 2, OMA.hA2]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_succ,
    adjointGenerator]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp only
  have h1 : (1 : ℚ) + s ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℚ) + s ^ 2 + (s ^ 2) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [OMA.hTrB, div_eq_iff h1]
    ring
  · rw [OMA.hTrA, div_eq_iff h2]
    ring
