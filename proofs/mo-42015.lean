import OMAStatements.S_mo_42015
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

lemma det_unitary_expr (u : OMA.S_mo_42015.U) :
    (u.val.det) * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det) = (1 : ℂ) := by
  have hm : u.val * (u⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa using congrArg (fun x : OMA.S_mo_42015.U => x.val) (mul_inv_cancel u)
  calc
    u.val.det * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det) = u.val.det * (u⁻¹).val.det := by simp
    _ = (u.val * (u⁻¹).val).det := by rw [Matrix.det_mul]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by rw [hm]
    _ = 1 := Matrix.det_one

theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  intro q hq
  rintro ⟨I, hI1, hI2⟩
  have heq : (fun _ : OMA.S_mo_42015.U => (1 : ℂ) * 1) =
      (fun u => (u.val.det) * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det)) := by
    funext u
    simpa using (det_unitary_expr u).symm
  have hv : I (fun u => (u.val.det) * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det)) = 1 := by
    rw [← heq]
    simpa using hI1
  rw [hI2] at hv
  have hrho : (OMA.S_mo_42015.rho q).det = q := by
    simp [OMA.S_mo_42015.rho]
  rw [hrho] at hv
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz] at hv
    simp at hv
  apply hq
  exact (eq_comm.mp ((div_eq_one_iff_eq hq0).mp (by simpa using hv)))
