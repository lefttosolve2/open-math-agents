import OMAStatements.S_mo_260424
import Mathlib

namespace OMA.P_mo_260424

open Matrix
open scoped ComplexOrder

/-- Explicit rational 2×2 counterexample:
`A = ![![3, 4], ![0, 0]]`, `B = ![![9/5, 12/5], ![12/5, 16/5]] = (1/5) * Aᴴ * A`.
Then `B` is positive semidefinite, `B * B = Aᴴ * A`, and `(B 0 0).re = 9/5 < 3 = ‖A 0 0‖`. -/
theorem solution :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ), B.PosSemidef ∧
      B * B = Aᴴ * A ∧ ∃ i : Fin 2, (B i i).re < ‖A i i‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![(3 : ℂ), 4], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := ![![(9 / 5 : ℂ), 12 / 5], ![12 / 5, 16 / 5]]
  refine ⟨A, B, ?_, ?_, 0, ?_⟩
  · -- Prove `B.PosSemidef` directly via `Matrix.posSemidef_iff_dotProduct_mulVec`.
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [B]
    · intro x
      have hquad : star x ⬝ᵥ (B *ᵥ x) =
          (1 / 5 : ℂ) * (star (3 * x 0 + 4 * x 1) * (3 * x 0 + 4 * x 1)) := by
        simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, star_add, star_mul', Complex.star_def, map_ofNat]
        ring
      rw [hquad]
      have h1 : (0 : ℂ) ≤ (1 / 5 : ℂ) := by
        rw [Complex.le_def]; norm_num
      have h2 : (0 : ℂ) ≤ star (3 * x 0 + 4 * x 1) * (3 * x 0 + 4 * x 1) :=
        star_mul_self_nonneg _
      exact mul_nonneg h1 h2
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  · simp [B, A]
    norm_num

end OMA.P_mo_260424

theorem OMA.solution : type_of% @OMA.S_mo_260424.main :=
  OMA.P_mo_260424.solution
