import OMAStatements.S_arxiv_2502_18575
import Mathlib

/-!
Both identities are finite computations: clear the (nonzero) denominators, write the trace of
`H * M ^ 3` with `H` diagonal as `∑ i, H i i * (M * (M * M)) i i`, expand the matrix products
entrywise over `Fin 4` and `Fin 9`, and compare the resulting polynomials in `s` with `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp only
  have h1 : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
  have h2 : (1 + s ^ 2 + (s ^ 2) ^ 2 : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff h1, pow_three (OMA.S_arxiv_2502_18575.fundamentalGenerator s)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
    simp [Matrix.mul_apply, Fin.sum_univ_four, OMA.S_arxiv_2502_18575.fundamentalGenerator]
    ring
  · rw [div_eq_iff h2, pow_three (OMA.S_arxiv_2502_18575.adjointGenerator s)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, OMA.S_arxiv_2502_18575.adjointGenerator]
    ring
