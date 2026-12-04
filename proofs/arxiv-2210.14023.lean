import OMAStatements.S_arxiv_2210_14023

open Matrix OMA.S_arxiv_2210_14023
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  let K := P⁻¹*B*P⁻¹
  let R := CFC.sqrt K
  have hP : P.PosDef := hA.isStrictlyPositive.sqrt.posDef
  have hQ : Q.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hPu : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.mpr hP.isUnit
  have hQu : IsUnit Q⁻¹ := isUnit_nonsing_inv_iff.mpr hQ.isUnit
  have hP' : star P = P := hP.isHermitian.eq
  have hPi : star P⁻¹ = P⁻¹ := hP.isHermitian.inv.eq
  have hQi : star Q⁻¹ = Q⁻¹ := hQ.isHermitian.inv.eq
  have hK : K.PosDef := by
    simpa only [K,hPi] using hPu.posDef_star_left_conjugate_iff.mpr hB
  have hR : R.PosDef := hK.isStrictlyPositive.sqrt.posDef
  have hR' : star R = R := hR.isHermitian.eq
  have hRR : R*R = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hQQ : Q*Q = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hPPi : P*P⁻¹ = 1 := mul_nonsing_inv _ ((P.isUnit_iff_isUnit_det).mp hP.isUnit)
  have hPiP : P⁻¹*P = 1 := nonsing_inv_mul _ ((P.isUnit_iff_isUnit_det).mp hP.isUnit)
  have hQQi : Q*Q⁻¹ = 1 := mul_nonsing_inv _ ((Q.isUnit_iff_isUnit_det).mp hQ.isUnit)
  have hQiQ : Q⁻¹*Q = 1 := nonsing_inv_mul _ ((Q.isUnit_iff_isUnit_det).mp hQ.isUnit)
  have hPB : P*K*P = B := by
    dsimp [K]
    simp only [mul_assoc]
    rw [hPiP,mul_one,← mul_assoc P P⁻¹ B,hPPi,one_mul]
  let U := R*P*Q⁻¹
  have hU : IsUnit U := (hR.isUnit.mul hP.isUnit).mul hQu
  refine ⟨U,hU.mem_unitary_of_star_mul_self ?_,?_⟩
  · calc
      star U * U = Q⁻¹ * (P * (R*R) * P) * Q⁻¹ := by
        simp only [U, star_mul, hQi, hP', hR', mul_assoc]
      _ = Q⁻¹ * B * Q⁻¹ := by rw [hRR, hPB]
      _ = 1 := by rw [← hQQ, ← mul_assoc Q⁻¹ Q Q, hQiQ, one_mul,hQQi]
  · change P*R*P = P*(R*P*Q⁻¹)*Q
    simp only [mul_assoc, hQiQ, mul_one]
