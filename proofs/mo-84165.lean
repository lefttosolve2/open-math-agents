import OMAStatements.S_mo_84165
import Mathlib

open MvPolynomial OMA.S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  let z : Fin 5 → ℂ := 1
  have hz : z ≠ 0 := by
    intro hx
    have hx' := congrFun hx (0 : Fin 5)
    exact one_ne_zero hx'
  have hval : eval z (F (-1)) = 0 := by
    norm_num [F, z, Fin.sum_univ_succ, Fin.prod_univ_succ]
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) z hz hval
  apply hi
  fin_cases i <;>
    norm_num [F, z, Fin.sum_univ_succ, Fin.prod_univ_succ, pderiv_mul, pderiv_pow, pderiv_X] <;> ring
