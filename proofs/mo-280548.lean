import OMAStatements.S_mo_280548

open OMA.S_mo_280548
open TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280548.main) := by
  intro h
  obtain ⟨T, hcomm, hunit, _⟩ := h ℚ (Polynomial ℚ)
  let leftCoeff : (Polynomial ℚ)ᵐᵒᵖ →ₗ[ℚ] ℚ :=
    (Polynomial.lcoeff ℚ 0).comp (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap
  let F : ((Polynomial ℚ)ᵐᵒᵖ ⊗[ℚ] Polynomial ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift (((LinearMap.mul ℚ ℚ).comp leftCoeff).compl₂ (Polynomial.lcoeff ℚ 1))
  have hF (p : (Polynomial ℚ)ᵐᵒᵖ) (q : Polynomial ℚ) :
      F (p ⊗ₜ[ℚ] q) = (MulOpposite.unop p).coeff 0 * q.coeff 1 := by
    simp only [F, leftCoeff, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply_apply, Polynomial.lcoeff_apply] <;> rfl
  have hMult (p : (Polynomial ℚ)ᵐᵒᵖ) (q : Polynomial ℚ) :
      mult ℚ (Polynomial ℚ) (p ⊗ₜ[ℚ] q) = MulOpposite.unop p * q := by
    simp only [mult, TensorProduct.lift.tmul, LinearMap.comp_apply,
      LinearMap.mul_apply_apply] <;> rfl
  have hCoeff (t : (Polynomial ℚ)ᵐᵒᵖ ⊗[ℚ] Polynomial ℚ) :
      F (((1 : (Polynomial ℚ)ᵐᵒᵖ) ⊗ₜ[ℚ] (Polynomial.X : Polynomial ℚ)) * t) -
        F (t * (MulOpposite.op (Polynomial.X : Polynomial ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ))) =
          Polynomial.constantCoeff (mult ℚ (Polynomial ℚ) t) := by
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp only [mul_zero, zero_mul, map_zero, sub_zero]
    · intro p q
      have hShift : (Polynomial.X * q).coeff 1 = q.coeff 0 :=
        Polynomial.coeff_X_mul q 0
      have hX : (Polynomial.X : Polynomial ℚ).coeff 0 = 0 := by simp
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hF, hMult,
        MulOpposite.unop_mul, MulOpposite.unop_op, hShift, Polynomial.constantCoeff_apply,
        Polynomial.mul_coeff_zero, hX, zero_mul, sub_zero]
    · intro s t hs ht
      simp only [mul_add, add_mul, map_add]
      rw [← hs, ← ht]
      abel
  have hzero := hCoeff T
  rw [hcomm (Polynomial.X : Polynomial ℚ), sub_self, hunit, map_one] at hzero
  exact zero_ne_one hzero
