import OMAStatements.S_mo_433840

namespace OMA.P_mo_433840

theorem solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, fun b hb heq => ?_⟩
  have hstar : star b ≠ 0 := star_ne_zero.mpr hb
  have hmul : (b⁻¹ * (star b)⁻¹) * (b * star b) = (-1 : ℂ) * (b * star b) :=
    congrArg (· * (b * star b)) heq
  have hlhs : (b⁻¹ * (star b)⁻¹) * (b * star b) = 1 := by
    field_simp [hb, hstar]
  rw [hlhs] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.one_re, neg_one_mul, Complex.neg_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
  nlinarith [sq_nonneg b.re, sq_nonneg b.im]

end OMA.P_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main :=
  OMA.P_mo_433840.solution
