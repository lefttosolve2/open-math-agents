import OMAStatements.S_mo_208158
import Mathlib

namespace OMA.P_mo_208158

open OMA.S_mo_208158

/-- The witness matrix (the matrix N of answer 208394). -/
def W : Matrix (Fin 3) (Fin 3) ℤ := !![38, 30, 16; 19, -25, -7; -38, 5, 9]

theorem det_W : W.det = -18050 := by
  simp [W, Matrix.det_fin_three]

theorem solution' :
    ∃ (m : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ),
      m ≠ 0 ∧ M.det ≠ 0 ∧ ∀ X : Fin 3 → ℤ, m * f X = f0 (M.mulVec X) := by
  refine ⟨-95, W, by norm_num, by rw [det_W]; norm_num, fun X => ?_⟩
  simp [f, f0, W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

end OMA.P_mo_208158

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := OMA.P_mo_208158.solution'
