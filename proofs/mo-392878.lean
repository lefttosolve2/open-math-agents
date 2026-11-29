import OMAStatements.S_mo_392878
import Mathlib

open OMA.S_mo_392878

/-!
Lower bound: the block-diagonal matrix with three blocks `[[0, -1], [1, 0]]` is orthogonal and
squares to `-I`. Upper bound: two anticommuting matrices `A`, `B` with `A^2 = B^2 = -I` give an
algebra map from Hamilton's quaternions over `ℚ` (a division ring of dimension 4 over `ℚ`) to
`M_6(ℚ)`, making `ℚ^6` a vector space over the quaternions; the tower law then gives `4 ∣ 6`.
-/

namespace OMA.S_mo_392878.Pf

theorem no_two (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let q : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := A, j := B, k := A * B,
      i_mul_i := by rw [hA]; simp,
      j_mul_j := by rw [hB]; simp,
      i_mul_j := rfl,
      j_mul_i := by
        rw [zero_smul, zero_sub]
        exact eq_neg_of_add_eq_zero_right hAB }
  let φ : Quaternion ℚ →ₐ[ℚ] Matrix (Fin 6) (Fin 6) ℚ := QuaternionAlgebra.lift q
  let ψ : Quaternion ℚ →ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] _).toAlgHom.comp φ
  let _ : Module (Quaternion ℚ) (Fin 6 → ℚ) := Module.compHom (Fin 6 → ℚ) ψ.toRingHom
  have _ : IsScalarTower ℚ (Quaternion ℚ) (Fin 6 → ℚ) := ⟨fun r x v => by
    show ψ (r • x) v = r • ψ x v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℚ (Quaternion ℚ) (Fin 6 → ℚ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h
  omega

def J6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0]

theorem J6_orth : J6.transpose * J6 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply, Fin.sum_univ_succ]

theorem J6_sq : J6 * J6 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply, Fin.sum_univ_succ]

end OMA.S_mo_392878.Pf

open OMA.S_mo_392878.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨⟨fun _ => J6, fun _ => J6_orth, fun _ => J6_sq, fun i j hij => ?_⟩, ?_⟩
  · exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨A, -, hsq, hanti⟩
    by_contra hm
    push_neg at hm
    exact no_two (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (hsq _) (hsq _)
      (hanti _ _ (by simp [Fin.ext_iff]))
