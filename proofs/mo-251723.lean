import OMAStatements.S_mo_251723
import Mathlib

/-!
# Proof of MathOverflow 251723 (Characteristic polynomial of a 2×2 involution of det -1)

For any `2 × 2` matrix `M` over a field `K` satisfying `M * M = 1` and `M.det = -1`,
expanding `(M 0 0 + M 1 1)² = (M²)_{00} + (M²)_{11} + 2 det(M) = 1 + 1 - 2 = 0` yields
`M.trace = 0`. Hence `M.charpoly = X ^ 2 - 1` and `det (M ± 1) = det M ± trace M + 1 = 0`.
-/

namespace OMA.P_mo_251723

open OMA.S_mo_251723
open Polynomial

theorem proof_main :
    ∀ (K : Type) [Field K] [CharZero K] (M : Matrix (Fin 2) (Fin 2) K),
      M * M = 1 → M.det = -1 →
        M.charpoly = X ^ 2 - 1 ∧ (M - 1).det = 0 ∧ (M + 1).det = 0 := by
  intro K _ _ M hmm hdet
  have h00 := congrFun (congrFun hmm 0) 0
  have h11 := congrFun (congrFun hmm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00 h11
  have hdet' := hdet
  rw [Matrix.det_fin_two] at hdet
  have htr_sq : (M 0 0 + M 1 1) ^ 2 = 0 := by
    linear_combination h00 + h11 + 2 * hdet
  have htr0 : M 0 0 + M 1 1 = 0 := sq_eq_zero_iff.mp htr_sq
  have htr : M.trace = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr0
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, htr, hdet']
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply]
    norm_num
    linear_combination hdet - htr0
  · rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply]
    norm_num
    linear_combination hdet + htr0

end OMA.P_mo_251723

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := @OMA.P_mo_251723.proof_main
