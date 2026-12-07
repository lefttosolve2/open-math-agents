import OMAStatements.S_mo_402575
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr hr1
  have hden : 1-r^2 ≠ 0 := by nlinarith [sq_nonneg r]
  have hplus : 1+r ≠ 0 := by linarith
  dsimp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  constructor
  · simp [Fin.sum_univ_succ]
    field_simp
    ring
  · have heq : (∑ i : Fin 2, ∑ j : Fin 2,
        (!![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) = 2/(1+r) := by
      simp [Fin.sum_univ_succ]
      field_simp
      ring
    simp [Fin.sum_univ_succ] at heq ⊢
    rw [heq]
    rw [div_le_iff₀ (by linarith : 0 < 1+r)]
    linarith