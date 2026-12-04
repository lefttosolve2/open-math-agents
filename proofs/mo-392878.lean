import OMAStatements.S_mo_392878
import Mathlib

-- Problem: Hurwitz-Radon problem for Q^n
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- One matrix exists: three copies of the rotation by a quarter turn. Two cannot exist: two
-- anticommuting square roots of -1 make Q^6 a vector space over the rational quaternions, which form
-- a division ring of dimension 4 over Q, so the dimension 6 would have to be a multiple of 4.

namespace MO392878

open Quaternion

def J : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0]

lemma J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

lemma J_orth : J.transpose * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]

lemma no_pair (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let q : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := A
      j := B
      k := A * B
      i_mul_i := by rw [hA]; simp
      j_mul_j := by rw [hB]; simp
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub]; exact eq_neg_of_add_eq_zero_right hAB }
  let φ : ℍ[ℚ] →ₐ[ℚ] Matrix (Fin 6) (Fin 6) ℚ := q.liftHom
  let ψ : ℍ[ℚ] →ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] _).toAlgHom.comp φ
  letI : Module ℍ[ℚ] (Fin 6 → ℚ) :=
    Module.compHom (Fin 6 → ℚ) (ψ : ℍ[ℚ] →+* Module.End ℚ (Fin 6 → ℚ))
  haveI : IsScalarTower ℚ ℍ[ℚ] (Fin 6 → ℚ) := ⟨fun c h v => by
    show ψ (c • h) v = c • ψ h v
    rw [map_smul, LinearMap.smul_apply]⟩
  have h := Module.finrank_mul_finrank ℚ ℍ[ℚ] (Fin 6 → ℚ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h
  omega

end MO392878

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  constructor
  · show ∃ A : Fin 1 → Matrix (Fin 6) (Fin 6) ℚ,
      (∀ i, (A i).transpose * A i = 1) ∧ (∀ i, A i * A i = -1) ∧
      (∀ i j, i ≠ j → A i * A j + A j * A i = 0)
    exact ⟨fun _ => MO392878.J, fun _ => MO392878.J_orth, fun _ => MO392878.J_sq,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
  · intro m hm
    obtain ⟨A, -, hsq, hanti⟩ := hm
    by_contra hlt
    have h1 : 1 < m := by omega
    have h0 : 0 < m := by omega
    exact MO392878.no_pair (A ⟨0, h0⟩) (A ⟨1, h1⟩) (hsq _) (hsq _)
      (hanti _ _ (by simp [Fin.ext_iff]))
