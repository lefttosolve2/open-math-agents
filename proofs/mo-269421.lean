import OMAStatements.S_mo_269421
import Mathlib

/-!
# Proof of reflection matrix identities (`mo-269421`)

Direct finite entrywise and diagonal determinant verification for the
two explicit reflection matrices `R = diag(1, -1)` and `S = diag(-1, 1, 1)`.
-/

namespace OMA.P_mo_269421

private lemma solve_main :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    R.transpose * R = 1 ∧ S.transpose * S = 1 ∧ R * R = 1 ∧ S * S = 1 ∧
      R.det = -1 ∧ S.det = -1 ∧ R.det * S.det = 1 := by
  dsimp
  have hRdet : (Matrix.diagonal ![1, (-1 : ℝ)]).det = -1 := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_two]
  have hSdet : (Matrix.diagonal ![(-1 : ℝ), 1, 1]).det = -1 := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  refine ⟨?_, ?_, ?_, ?_, hRdet, hSdet, by rw [hRdet, hSdet]; norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

end OMA.P_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main :=
  OMA.P_mo_269421.solve_main
