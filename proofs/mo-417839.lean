import OMAStatements.S_mo_417839
import Mathlib

/-!
Take the algebra of `3 × 3` complex upper triangular matrices with constant diagonal,
`λ I + N` with `N` strictly upper triangular, normed by the `L∞` operator norm. It is a closed
(finite-dimensional) subalgebra, so complete. It is noncommutative (`E₁₂ E₂₃ ≠ E₂₃ E₁₂`). An element
with `λ ≠ 0` has the explicit inverse `λ⁻¹ I - λ⁻² N + λ⁻³ N²`, which lies in the algebra. If
`λ = 0`, then `a y + 1` has diagonal `1` for every `y`, hence is invertible, so `a` lies in the
Jacobson radical.
-/

namespace OMA.P417839

open Matrix


/-- The defining conditions of the algebra. -/
def P (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0

/-- Upper triangular `3 × 3` matrices with constant diagonal. -/
def S : Subalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M | P M}
  mul_mem' := by
    rintro a b ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5] <;> ring
  add_mem' := by
    rintro a b ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  algebraMap_mem' := by
    intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The explicit inverse of `λ I + N`. -/
noncomputable def invMat (a : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a 0 0)⁻¹, -(a 0 1) / (a 0 0) ^ 2, (a 0 1 * a 1 2 - a 0 2 * a 0 0) / (a 0 0) ^ 3;
     0, (a 0 0)⁻¹, -(a 1 2) / (a 0 0) ^ 2;
     0, 0, (a 0 0)⁻¹]

lemma isUnit_of_diag (a : S) (ha : (a : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0) : IsUnit a := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a.2
  set A : Matrix (Fin 3) (Fin 3) ℂ := (a : Matrix (Fin 3) (Fin 3) ℂ) with hA
  have hmem : invMat A ∈ S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [invMat]
  have h1 : A * invMat A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invMat, Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, Matrix.one_apply] <;>
      field_simp <;> ring
  have h2 : invMat A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invMat, Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, Matrix.one_apply] <;>
      field_simp <;> ring
  exact ⟨⟨a, ⟨invMat A, hmem⟩, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩

end OMA.P417839

open OMA.P417839 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_417839.main := by
  let _ : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
  refine ⟨S, inferInstance, inferInstance,
    @FiniteDimensional.complete ℂ S _ _ _ _ _ SeminormedAddCommGroup.to_isUniformAddGroup _ _ _, ?_, ?_⟩
  · have e12 : (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ∈ S := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
    have e23 : (!![0, 0, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ∈ S := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
    refine ⟨⟨_, e12⟩, ⟨_, e23⟩, fun h => ?_⟩
    have := congrArg (fun M : S => (M : Matrix (Fin 3) (Fin 3) ℂ) 0 2) h
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  · intro a
    by_cases ha : (a : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0
    · right
      rw [Ideal.mem_jacobson_iff]
      intro y
      obtain ⟨a1, a2, -, -, -⟩ := a.2
      have hd : ((y * a + 1 : S) : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, ha, a1, a2]
      obtain ⟨u, hu⟩ := isUnit_of_diag (y * a + 1) hd
      refine ⟨(↑u⁻¹ : S), ?_⟩
      have hinv : (↑u⁻¹ : S) * (y * a + 1) = 1 := by rw [← hu]; exact u.inv_mul
      rw [Ideal.mem_bot]
      calc (↑u⁻¹ : S) * y * a + ↑u⁻¹ - 1 = (↑u⁻¹ : S) * (y * a + 1) - 1 := by
            rw [mul_add, mul_one, mul_assoc]
        _ = 0 := by rw [hinv, sub_self]
    · left
      exact isUnit_of_diag a ha
