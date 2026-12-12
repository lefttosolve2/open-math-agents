import OMAStatements.S_mo_49878
import Mathlib

/-!
# Proof of mo-49878

Verifies the matrix-vector products `Am 7 *ᵥ v₁ = e₀`, `Bm 8 *ᵥ v₂ = e₀`,
and the factorial rescaling identity for `i : Fin 8` by unfolding
`Matrix.mulVec` over `Fin.sum_univ_succ` and simplifying with `norm_num`.
-/

namespace OMA.P_mo_49878

open OMA.S_mo_49878

theorem main_proof :
    (Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 ∧
    (Bm 8).mulVec ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] = Pi.single 0 1 ∧
    (∀ i : Fin 8, (![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i) * (((i : ℕ) + 1).factorial : ℚ)
      = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
    · simp only [Am, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num [Nat.choose]
  · ext i
    fin_cases i <;>
    · simp only [Bm, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num [Nat.choose]
  · intro i
    fin_cases i <;>
    · simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      norm_num [Nat.factorial]

end OMA.P_mo_49878

theorem OMA.solution : type_of% @OMA.S_mo_49878.main := OMA.P_mo_49878.main_proof
