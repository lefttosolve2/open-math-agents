import OMAStatements.S_mo_67270
import Mathlib

namespace OMA67270

def A0 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, -1, -1, -1, 0, -1, -1; 0, 0, 1, 1, 0, 0, 1, 1; 1, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 1, 0; 1, -1, 1, -1, 0, 0, 1, 0; -1, 1, 1, -1, 0, 0, 1, 0;
    -1, 0, 0, -1, 0, 0, 0, 0; 1, 0, 0, -1, 1, -1, 0, 0]

def B0 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, (-1/2), (1/2), 0, 0;
    0, 0, -2, -1, (1/2), (1/2), -1, 0; 0, 0, -1, 0, 0, 0, -1, 0; -1, -1, 0, 0, 0, 0, 0, 0;
    -1, -1, 2, 0, 0, 0, 1, -1; 0, 0, 1, 1, 0, 0, 0, 0; 0, 1, 2, 0, (-1/2), (-1/2), 2, 0]

theorem AB : A0 * B0 = 1 := by decide +kernel

def e : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

theorem diag0 : ∀ i : Fin 4, ∀ r s : Fin 2, A0 (e (i, r)) (e (i, s)) = 0 := by decide +kernel

theorem blocks : ∀ i j : Fin 4,
    Matrix.det (fun r s : Fin 2 => A0 (e (i, r)) (e (j, s))) = 0 := by
  intro i j
  have h := Matrix.det_fin_two (fun r s : Fin 2 => A0 (e (i, r)) (e (j, s)) : Matrix (Fin 2) (Fin 2) ℚ)
  rw [h]
  revert i j
  decide +kernel

end OMA67270

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨OMA67270.A0.submatrix OMA67270.e OMA67270.e, OMA67270.B0.submatrix OMA67270.e OMA67270.e,
    fun i r s => OMA67270.diag0 i r s, fun i j => OMA67270.blocks i j, ?_⟩
  rw [Matrix.submatrix_mul_equiv, OMA67270.AB, Matrix.submatrix_one_equiv]
