import OMAStatements.S_mo_460581

namespace OMA.P_mo_460581

open OMA.S_mo_460581
open scoped Matrix

theorem solution : ∀ (a b : ℝ) (h : a^2 + b^2 = 1),
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![a^2, a*b; a*b, b^2]
    P.transpose = P ∧ P * P * P - P = 0 ∧
    ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j := by
  intro a b h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (a ^ 4 + a ^ 2 * b ^ 2 + a ^ 2) * h
    · linear_combination (a ^ 3 * b + a * b ^ 3 + a * b) * h
    · linear_combination (a ^ 3 * b + a * b ^ 3 + a * b) * h
    · linear_combination (a ^ 2 * b ^ 2 + b ^ 4 + b ^ 2) * h
  · intro v
    simp [Fin.sum_univ_two]
    have hsq : v 0 * a ^ 2 * v 0 + v 0 * (a * b) * v 1 +
        (v 1 * (a * b) * v 0 + v 1 * b ^ 2 * v 1) = (a * v 0 + b * v 1) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _

end OMA.P_mo_460581

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := OMA.P_mo_460581.solution
