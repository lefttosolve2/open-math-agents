import OMAStatements.S_mo_84165
import Mathlib
open OMA.S_mo_84165
open MvPolynomial
namespace OMAAux_S_mo_84165

theorem main_aux : ¬ (∀ ψ : ℂ, ψ ^ 5 ≠ 1 → ∀ z : Fin 5 → ℂ, z ≠ 0 → eval z (F ψ) = 0 →
    ∃ i, eval z (pderiv i (F ψ)) ≠ 0) := by
  intro h
  have h1 := h (-1) (by norm_num) (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this) (by simp [F])
  obtain ⟨i, hi⟩ := h1
  apply hi
  fin_cases i <;> simp [F, Fin.prod_univ_succ, Fin.sum_univ_succ] <;> norm_num
end OMAAux_S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by exact @OMAAux_S_mo_84165.main_aux
