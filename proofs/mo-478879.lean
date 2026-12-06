import OMAStatements.S_mo_478879

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  dsimp only
  let A := Polynomial ℚ
  let _ : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, fun hproj => ?_⟩
  let μ : (A ⊗[ℚ] A) →ₗ[A ⊗[ℚ] A] A := Algebra.linearMap (A ⊗[ℚ] A) A
  have hμ_surj : Function.Surjective μ := by
    intro a
    refine ⟨a ⊗ₜ[ℚ] 1, ?_⟩
    change Algebra.TensorProduct.lmul' (S := A) ℚ (a ⊗ₜ[ℚ] 1) = a
    simp
  obtain ⟨s, hs⟩ := Module.projective_lifting_property μ LinearMap.id hμ_surj
  have hs1 : μ (s 1) = 1 := LinearMap.congr_fun hs 1
  let δ : A ⊗[ℚ] A := Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X
  have hμδ : algebraMap (A ⊗[ℚ] A) A δ = 0 := by
    change Algebra.TensorProduct.lmul' (S := A) ℚ δ = 0
    simp [δ]
  have hδsmul : δ • (1 : A) = 0 := by
    rw [Algebra.smul_def, hμδ, zero_mul]
  have hδmul : δ * s 1 = 0 := by
    calc
      δ * s 1 = δ • s 1 := rfl
      _ = s (δ • (1 : A)) := (map_smul s δ (1 : A)).symm
      _ = s 0 := by rw [hδsmul]
      _ = 0 := map_zero s
  let e : (A ⊗[ℚ] Polynomial ℚ) ≃ₐ[ℚ] Polynomial A := (polyEquivTensor ℚ A).symm
  have he_mul : e δ * e (s 1) = 0 := by
    rw [← map_mul, hδmul, map_zero]
  have heδ : e δ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p => p.coeff 1) h0
    have hX1 : e (Polynomial.X ⊗ₜ[ℚ] (1 : A)) = Polynomial.C Polynomial.X := by
      apply (polyEquivTensor ℚ A).injective
      simp [e]
    have h1X : e ((1 : A) ⊗ₜ[ℚ] Polynomial.X) = Polynomial.X := by
      apply (polyEquivTensor ℚ A).injective
      simp [e]
    have hδeq : e δ = Polynomial.C Polynomial.X - Polynomial.X := by
      simp [δ, hX1, h1X]
    rw [hδeq] at h1
    simp at h1
  have hes1 : e (s 1) = 0 := (mul_eq_zero.mp he_mul).resolve_left heδ
  have hs1_zero : s 1 = 0 := e.injective (by simpa using hes1)
  rw [hs1_zero, map_zero] at hs1
  exact zero_ne_one hs1
