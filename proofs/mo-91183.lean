import OMAStatements.S_mo_91183
import Mathlib

/-!
An explicit example: the points `(1, 0)`, `(2, 0)`, `(2, 1)` give the column `m = (1, 2, 2)`,
of norm `s = 3`, with `u = (1/3, 2/3, 2/3)` and `v = 1`. The factor `z = (1, 2, 2)` has loss zero,
while the scaled singular vector `u * sqrt 3` has loss `(2/3)^2 + (4/3)^2 + (4/3)^2 = 4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  have hcol : ∀ i, OMA.S_mo_91183.column ![((1 : ℝ), (0 : ℝ)), (2, 0), (2, 1)] i
      = (![1, 2, 2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [OMA.S_mo_91183.column]
  have hcol' : OMA.S_mo_91183.column ![((1 : ℝ), (0 : ℝ)), (2, 0), (2, 1)]
      = (![1, 2, 2] : Fin 3 → ℝ) := funext hcol
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hz : OMA.S_mo_91183.loss (OMA.S_mo_91183.column ![((1 : ℝ), (0 : ℝ)), (2, 0), (2, 1)])
      ![1, 2, 2] = 0 := by
    rw [hcol']
    simp [OMA.S_mo_91183.loss]
  have hu : OMA.S_mo_91183.loss (OMA.S_mo_91183.column ![((1 : ℝ), (0 : ℝ)), (2, 0), (2, 1)])
      (fun i => (![1 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i * Real.sqrt 3) = 4 := by
    rw [hcol']
    have e1 : (1 : ℝ) / 3 * Real.sqrt 3 * (1 / 3 * Real.sqrt 3) = 1 / 3 := by
      linear_combination (1 / 9 : ℝ) * h3
    have e2 : (2 : ℝ) / 3 * Real.sqrt 3 * (1 / 3 * Real.sqrt 3) = 2 / 3 := by
      linear_combination (2 / 9 : ℝ) * h3
    simp only [OMA.S_mo_91183.loss, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e1, e2]
    norm_num
  refine ⟨![((1 : ℝ), (0 : ℝ)), (2, 0), (2, 1)], ![1 / 3, 2 / 3, 2 / 3], ![1, 2, 2], 3, 1,
    ?_, by norm_num, ?_, by norm_num, ?_, hz, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simp [Fin.sum_univ_three]
    norm_num
  · intro i
    rw [hcol i]
    fin_cases i <;> simp
  · rw [hz, hu]
    norm_num
