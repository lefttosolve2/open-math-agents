import OMAStatements.S_mo_84165

namespace OMA.P_mo_84165
open OMA.S_mo_84165 MvPolynomial

theorem disproof : ¬ (∀ ψ : ℂ, ψ ^ 5 ≠ 1 → ∀ z : Fin 5 → ℂ, z ≠ 0 → eval z (F ψ) = 0 →
    ∃ i, eval z (pderiv i (F ψ)) ≠ 0) := by
  intro H
  have hψ : (-1 : ℂ) ^ 5 ≠ 1 := by norm_num
  let z : Fin 5 → ℂ := fun _ => 1
  have hz : z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hF : eval z (F (-1)) = 0 := by
    simp [F, z, Fin.sum_univ_five, Fin.prod_univ_five]
    norm_num
  obtain ⟨i, hi⟩ := H (-1) hψ z hz hF
  apply hi
  fin_cases i <;>
    simp [F, z, Fin.sum_univ_five, Fin.prod_univ_five, pderiv_X]

end OMA.P_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := OMA.P_mo_84165.disproof
