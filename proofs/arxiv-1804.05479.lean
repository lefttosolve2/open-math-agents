import OMAStatements.S_arxiv_1804_05479

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  open OMA.S_arxiv_1804_05479 in
  intro x a b ρ v hbx hxa hρ hv
  have reflect (u w : ℝ) (hu : w < u) : exitRatio (-ρ/v) u w = -1 - exitRatio (ρ/v) u w := by
    let r := ρ/v
    have hr : r ≠ 0 := div_ne_zero hρ hv.ne'
    let A := Real.exp (-2*r*u)
    let B := Real.exp (-2*r*w)
    have hA : A ≠ 0 := Real.exp_ne_zero _
    have hB : B ≠ 0 := Real.exp_ne_zero _
    have hBA : B - A ≠ 0 := by
      intro h
      have he := Real.exp_injective (sub_eq_zero.mp h)
      have h' : (2*r)*(u-w)=0 := by
        change -2*r*w = -2*r*u at he
        linear_combination he
      exact (mul_ne_zero (mul_ne_zero two_ne_zero hr) (sub_ne_zero.mpr hu.ne')) h'
    have hAB : A - B ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hBA))
    have hexp (z : ℝ) : Real.exp (-2 * (-ρ / v) * z) = (Real.exp (-2 * r * z))⁻¹ := by
      rw [← Real.exp_neg,neg_div]
      congr 1
      ring
    unfold exitRatio
    rw [hexp,hexp]
    change A⁻¹/(B⁻¹-A⁻¹) = -1 - A/(B-A)
    field_simp
    ring
  constructor
  · unfold upperMean
    rw [reflect a b (hbx.trans hxa),reflect x b hbx]
    ring
  · unfold lowerMean
    rw [reflect a b (hbx.trans hxa),reflect a x hxa]
    ring
