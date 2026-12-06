import OMAStatements.S_mo_84165
import Mathlib.Tactic

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  have hψ : ((-1 : ℂ)) ^ 5 ≠ 1 := by norm_num
  have hz : (fun _ : Fin 5 => (1 : ℂ)) ≠ 0 := by
    intro hz
    have := congrFun hz 0
    simp at this
  have hF : eval (fun _ : Fin 5 => (1 : ℂ)) (OMA.S_mo_84165.F (-1)) = 0 := by
    simp [OMA.S_mo_84165.F]
  obtain ⟨i, hi⟩ := h (-1) hψ (fun _ => 1) hz hF
  apply hi
  simp only [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_C, pderiv_X, smul_eq_mul, map_mul, eval_X, eval_C]
  fin_cases i <;> simp
