import OMAStatements.S_mo_330312
import Mathlib

/-!
# Proof for mo-330312: Projection-valued unitary matrices have column sums one

Taking the `(j, j)` diagonal entry of `uᴴ * u = 1` gives `∑ i, star (u i j) * u i j = 1`.
Since each `u i j` is a self-adjoint idempotent (`star (u i j) = u i j` and
`u i j * u i j = u i j`), every term simplifies to `u i j`, yielding `∑ i, u i j = 1`.
-/

open OMA.S_mo_330312

/-- Proof of `OMA.S_mo_330312.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hproj hu j
  have hdiag := congrFun (congrFun hu j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hsum : ∑ i : Fin n, star (u i j) * u i j = ∑ i : Fin n, u i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hproj i j).1, (hproj i j).2]
  rw [← hsum]
  exact hdiag
