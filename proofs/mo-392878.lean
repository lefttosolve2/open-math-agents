import OMAStatements.S_mo_392878
import Mathlib

open OMA.S_mo_392878 Quaternion

/-- Three planar rotations by a quarter turn. -/
def OMA.J392878 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0]

theorem OMA.Jt392878 : OMA.J392878.transpose * OMA.J392878 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.J392878, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]

theorem OMA.JJ392878 : OMA.J392878 * OMA.J392878 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.J392878, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Two anticommuting square roots of `-1` would make `ℚ^6` a vector space over the rational
quaternions, of rational dimension divisible by four. -/
theorem OMA.noquat392878 (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let q : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := A
      j := B
      k := A * B
      i_mul_i := by
        rw [hA]
        simp
      j_mul_j := by
        rw [hB]
        simp
      i_mul_j := rfl
      j_mul_i := by
        rw [zero_smul, zero_sub]
        exact eq_neg_of_add_eq_zero_right hAB }
  let ψ : ℍ[ℚ] →ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ)).toAlgHom.comp
      q.liftHom
  letI : Module ℍ[ℚ] (Fin 6 → ℚ) := Module.compHom _ ψ.toRingHom
  haveI : IsScalarTower ℚ ℍ[ℚ] (Fin 6 → ℚ) := ⟨fun c h v => by
    show ψ (c • h) v = c • ψ h v
    rw [map_smul]
    rfl⟩
  have h := Module.finrank_mul_finrank ℚ ℍ[ℚ] (Fin 6 → ℚ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨⟨fun _ => OMA.J392878, fun _ => OMA.Jt392878, fun _ => OMA.JJ392878,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩, ?_⟩
  rintro m ⟨A, -, hsq, hanti⟩
  by_contra hm
  have hm2 : 2 ≤ m := by omega
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  exact OMA.noquat392878 _ _ (hsq ⟨0, by omega⟩) (hsq ⟨1, by omega⟩) (hanti _ _ hne)
