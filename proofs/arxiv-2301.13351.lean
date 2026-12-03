import OMAStatements.S_arxiv_2301_13351

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG ht hk
  let S := CFC.sqrt M
  let c := (Δt*κ)⁻¹
  let D := (G⁻¹)ᵀ * M * G⁻¹
  have hS : S.PosDef := hM.isStrictlyPositive.sqrt.posDef
  have hSS : S*S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hSSi : S*S⁻¹ = 1 := mul_nonsing_inv _ ((S.isUnit_iff_isUnit_det).mp hS.isUnit)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨hS.isUnit,?_,?_⟩
  · have e : S*(1+c • (D*M))*S⁻¹ = 1+c • (S*D*S) := by
      rw [mul_add,mul_one,add_mul,hSSi,mul_smul_comm,smul_mul_assoc, ← hSS]
      have he : S*S*S⁻¹ = S := by rw [mul_assoc, hSSi, mul_one]
      rw [← mul_assoc S D (S*S),mul_assoc (S*D) (S*S) S⁻¹,he]
    simpa only [S,c,D,mul_assoc] using e
  · let T := G⁻¹*S
    have hTu : IsUnit T := (isUnit_nonsing_inv_iff.mpr hG).mul hS.isUnit
    have hstar : star T = S*(G⁻¹)ᵀ := by
      change (G⁻¹*S)ᴴ = _
      rw [conjTranspose_mul,hS.isHermitian.eq,conjTranspose_eq_transpose_of_trivial]
    have he : star T * M*T = S*D*S := by
      simp only [hstar, T, D, mul_assoc]
    have hp : (S*D*S).PosDef := he ▸ hTu.posDef_star_left_conjugate_iff.mpr hM
    simpa only [S,c,D,mul_assoc] using PosDef.one.add_posSemidef (hp.posSemidef.smul hc)
