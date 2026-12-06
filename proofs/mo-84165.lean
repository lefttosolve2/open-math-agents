import OMAStatements.S_mo_84165
import Mathlib

open MvPolynomial in
open OMA.S_mo_84165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  have hF : F (-1) = X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5 + X 4 ^ 5 +
      C (5 * (-1 : ℂ)) * (X 0 * X 1 * X 2 * X 3 * X 4) := by
    simp only [F, Fin.sum_univ_five, Fin.prod_univ_five]
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) (fun _ => 1) (by
      intro h0
      have := congrFun h0 0
      simp at this) (by
      rw [hF]
      simp
      norm_num)
  apply hi
  rw [hF]
  fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> norm_num
