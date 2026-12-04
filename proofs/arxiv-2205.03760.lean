import OMAStatements.S_arxiv_2205_03760

namespace OMA.P_arxiv_2205_03760

open OMA.S_arxiv_2205_03760 Matrix

theorem solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ
  dsimp only
  let Q := S * Sᵀ
  let A : Matrix (Fin n) (Fin n) ℝ := Sᵀ * S + γ • 1
  let B : Matrix (Fin m) (Fin m) ℝ := Q + γ • 1
  have hA_inj : Function.Injective A.mulVec := by
    intro u v huv
    have hdiff : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hquad : dotProduct (u - v) (A *ᵥ (u - v)) = 0 := by rw [hdiff, dotProduct_zero]
    have hexpand : dotProduct (u - v) (A *ᵥ (u - v)) =
        dotProduct (S *ᵥ (u - v)) (S *ᵥ (u - v)) + γ * dotProduct (u - v) (u - v) := by
      dsimp only [A]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hexpand] at hquad
    have h1 : 0 ≤ dotProduct (S *ᵥ (u - v)) (S *ᵥ (u - v)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : 0 ≤ dotProduct (u - v) (u - v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hdot0 : dotProduct (u - v) (u - v) = 0 := by nlinarith
    have hsum0 : ∀ i : Fin n, (u - v) i * (u - v) i = 0 := by
      intro i
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((u - v) j)) |>.mp hdot0
      exact h i (Finset.mem_univ i)
    ext i
    have hi : (u - v) i = 0 := mul_self_eq_zero.mp (hsum0 i)
    exact sub_eq_zero.mp hi
  have hB_inj : Function.Injective B.mulVec := by
    intro u v huv
    have hdiff : B *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hquad : dotProduct (u - v) (B *ᵥ (u - v)) = 0 := by rw [hdiff, dotProduct_zero]
    have hexpand : dotProduct (u - v) (B *ᵥ (u - v)) =
        dotProduct (Sᵀ *ᵥ (u - v)) (Sᵀ *ᵥ (u - v)) + γ * dotProduct (u - v) (u - v) := by
      dsimp only [B, Q]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hexpand] at hquad
    have h1 : 0 ≤ dotProduct (Sᵀ *ᵥ (u - v)) (Sᵀ *ᵥ (u - v)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : 0 ≤ dotProduct (u - v) (u - v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hdot0 : dotProduct (u - v) (u - v) = 0 := by nlinarith
    have hsum0 : ∀ i : Fin m, (u - v) i * (u - v) i = 0 := by
      intro i
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((u - v) j)) |>.mp hdot0
      exact h i (Finset.mem_univ i)
    ext i
    have hi : (u - v) i = 0 := mul_self_eq_zero.mp (hsum0 i)
    exact sub_eq_zero.mp hi
  have hA_bij : Function.Bijective A.mulVec :=
    ⟨hA_inj, LinearMap.surjective_of_injective (f := A.mulVecLin) hA_inj⟩
  have hB_bij : Function.Bijective B.mulVec :=
    ⟨hB_inj, LinearMap.surjective_of_injective (f := B.mulVecLin) hB_inj⟩
  have hA_det : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hA_inj (by rw [hv_ker, Matrix.mulVec_zero]))
  have hB_det : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hB_inj (by rw [hv_ker, Matrix.mulVec_zero]))
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det)
  have hcomm : Sᵀ * B = A * Sᵀ := by
    dsimp only [A, B, Q]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hpush : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc Sᵀ * B⁻¹ = 1 * (Sᵀ * B⁻¹) := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * (Sᵀ * B⁻¹) := by rw [← hA_inv_mul]
      _ = A⁻¹ * ((A * Sᵀ) * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * ((Sᵀ * B) * B⁻¹) := by rw [← hcomm]
      _ = A⁻¹ * (Sᵀ * (B * B⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * Sᵀ := by rw [hB_mul_inv, Matrix.mul_one]
  refine ⟨hA_bij, hB_bij, hpush, ?_, ?_⟩
  · intro c
    rw [← hpush, ← Matrix.mulVec_mulVec]
    ext j
    simp [Matrix.mulVec, dotProduct]
    rfl
  · calc (1 : Matrix (Fin m) (Fin m) ℝ) - S * A⁻¹ * Sᵀ
        = 1 - S * (A⁻¹ * Sᵀ) := by rw [Matrix.mul_assoc]
      _ = 1 - S * (Sᵀ * B⁻¹) := by rw [← hpush]
      _ = B * B⁻¹ - (S * Sᵀ) * B⁻¹ := by rw [hB_mul_inv, Matrix.mul_assoc]
      _ = (B - S * Sᵀ) * B⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (γ • (1 : Matrix (Fin m) (Fin m) ℝ)) * B⁻¹ := by
          dsimp only [B, Q]; rw [add_sub_cancel_left]
      _ = γ • B⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]

end OMA.P_arxiv_2205_03760

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main :=
  OMA.P_arxiv_2205_03760.solution
