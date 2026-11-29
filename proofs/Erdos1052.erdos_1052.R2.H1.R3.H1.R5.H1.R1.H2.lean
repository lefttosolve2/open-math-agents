import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1.H2 := by
  intro j hj
  have hpos : 0 < j := by omega
  let z := Complex.exp (2 * Real.pi * Complex.I / j)
  have hz : IsPrimitiveRoot z j := Complex.isPrimitiveRoot_exp j hpos.ne'
  have root (w : ℂ) (hw : IsPrimitiveRoot w j) :
      Polynomial.aeval w (Polynomial.cyclotomic j ℤ) = 0 := by
    rw [Polynomial.cyclotomic_eq_minpoly hw hpos, minpoly.aeval]
  refine ⟨z, z⁻¹, ?_, root z hz, root _ hz.inv⟩
  intro heq
  apply hz.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
  calc
    z ^ 2 = z * z⁻¹ := (pow_two z).trans (congrArg (z * ·) heq)
    _ = 1 := mul_inv_cancel₀ (hz.ne_zero hpos.ne')
