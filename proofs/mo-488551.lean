import OMAStatements.S_mo_488551
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

-- The product is [[1 + (a+b)c, a+b], [c, 1]]; conversely g with det 1 and g₂₂ = 1 is the product
-- for (a, b, c) = (g₁₂, 0, g₂₁).

namespace OMA.P488551

theorem prod_eq {K : Type} [Field K] (a b c : K) :
    !![1, a; 0, 1] * !![1, b; 0, 1] * !![1, 0; c, 1] =
      (!![1 + (a + b) * c, a + b; c, 1] : Matrix (Fin 2) (Fin 2) K) := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ring_nf

end OMA.P488551

open OMA.P488551 in
theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, by simp [Matrix.det_fin_two], fun a b c h => ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, c, rfl⟩
      rw [prod_eq, Matrix.det_fin_two]
      simp
    · rintro ⟨hdet, h11⟩
      refine ⟨g 0 1, 0, g 1 0, ?_⟩
      rw [prod_eq]
      rw [Matrix.det_fin_two, h11] at hdet
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h11]
      linear_combination -hdet
  · rw [prod_eq] at h
    have := congrFun (congrFun h 1) 1
    simp at this
