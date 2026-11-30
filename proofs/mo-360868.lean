import OMAStatements.S_mo_360868
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_360868.main := by
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin 2) ℝ, 2 * h = 1 :=
    ⟨C (1 / 2), by rw [← map_ofNat C 2, ← C_mul]; norm_num⟩
  refine ⟨0,
    ∑ i, (![1 - h * X 0, h * X 0, h * X 0, h * X 0, X 1, X 1] :
      Fin 6 → MvPolynomial (Fin 2) ℝ) i ^ 2,
    ∑ i, (![1 - h * X 1, h * X 1, h * X 1, h * X 1, X 0, X 0] :
      Fin 6 → MvPolynomial (Fin 2) ℝ) i ^ 2,
    ∑ i, (![1, X 0 + h * X 1, h * X 1, h * X 1, h * X 1] :
      Fin 5 → MvPolynomial (Fin 2) ℝ) i ^ 2,
    ⟨0, Fin.elim0, by simp⟩, ⟨6, _, rfl⟩, ⟨6, _, rfl⟩, ⟨5, _, rfl⟩, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  linear_combination (h * (-2 * X 0 ^ 3 + 2 * X 0 * X 1 ^ 2 - 2 * X 1 ^ 2) - X 0 ^ 3
    + X 0 ^ 2 * X 1 + X 0 ^ 2 + 2 * X 0 * X 1 ^ 2 - X 0 * X 1) * hh
