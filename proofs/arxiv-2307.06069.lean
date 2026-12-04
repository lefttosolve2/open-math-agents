import OMAStatements.S_arxiv_2307_06069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  intro m
  have h : ∀ n : ℕ, (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ n = !![1, 2 * (n : ℂ); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
