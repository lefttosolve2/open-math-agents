import OMAStatements.S_mo_410566
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace OMA.P_mo_410566

open OMA.S_mo_410566

/-- When `A11` is nonsingular and the `(m + 1) × (m + 1)` block matrix `A = [A11, a12; a21, α]`
is singular, vanishing of the Schur complement `α - a21 ⬝ᵥ A11⁻¹ a12` forces `(v1, 1)` to lie in
the kernel of `A` iff `A11 *ᵥ v1 + a12 = 0`. -/
theorem solution_main : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA11 hdet v1
  let B : Matrix (Fin m) Unit ℝ := Matrix.replicateCol Unit a12
  let C : Matrix Unit (Fin m) ℝ := Matrix.replicateRow Unit a21
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => α
  have hmul : (blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) =
      Sum.elim (A11.mulVec v1 + a12) (fun _ => a21 ⬝ᵥ v1 + α) := by
    rw [blockA, Matrix.fromBlocks_mulVec]
    ext i
    cases i with
    | inl i => simp [Matrix.mulVec, dotProduct]
    | inr u => simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  constructor
  · intro h
    ext i
    simpa using congrFun h (.inl i)
  · intro h
    let : Invertible A11 := Matrix.invertibleOfIsUnitDet A11 (isUnit_iff_ne_zero.mpr hA11)
    have hdet' := hdet
    rw [blockA, Matrix.det_fromBlocks₁₁] at hdet'
    have hschur_det : (D - C * ⅟A11 * B).det = 0 :=
      (mul_eq_zero.mp hdet').resolve_left hA11
    have hschur : (D - C * ⅟A11 * B) () () = 0 := by
      rw [← Matrix.det_unique (D - C * ⅟A11 * B)]
      exact hschur_det
    let V1 : Matrix (Fin m) Unit ℝ := Matrix.replicateCol Unit v1
    have hV1 : A11 * V1 = -B := by
      ext i u
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have hmul_eq : (A11 * V1) i u = A11.mulVec v1 i := by
        simp [V1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmul_eq, Matrix.neg_apply]
      exact eq_neg_of_add_eq_zero_left hi
    have hinv : V1 = -(⅟A11 * B) := by
      calc V1 = (⅟A11 * A11) * V1 := by rw [invOf_mul_self, Matrix.one_mul]
        _ = ⅟A11 * (A11 * V1) := by rw [Matrix.mul_assoc]
        _ = ⅟A11 * (-B) := by rw [hV1]
        _ = -(⅟A11 * B) := Matrix.mul_neg _ _
    have hbot : (D - C * ⅟A11 * B) () () = a21 ⬝ᵥ v1 + α := by
      have hCV : (C * V1) () () = a21 ⬝ᵥ v1 := by
        simp [C, V1, Matrix.mul_apply, dotProduct]
      calc (D - C * ⅟A11 * B) () ()
          = D () () - (C * (⅟A11 * B)) () () := by rw [Matrix.sub_apply, Matrix.mul_assoc]
        _ = α + (C * (-(⅟A11 * B))) () () := by
            rw [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_apply]
            rfl
        _ = α + (C * V1) () () := by rw [hinv]
        _ = a21 ⬝ᵥ v1 + α := by rw [hCV, add_comm]
    ext i
    cases i with
    | inl i => simpa using congrFun h i
    | inr u =>
      simp only [Sum.elim_inr, Pi.zero_apply]
      rw [← hbot, hschur]

end OMA.P_mo_410566

theorem OMA.solution : type_of% @OMA.S_mo_410566.main :=
  OMA.P_mo_410566.solution_main
