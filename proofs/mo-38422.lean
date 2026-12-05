import OMAStatements.S_mo_38422

open MeasureTheory

lemma OMA.aux_sig (T : ℝ) [hT : Fact (0 < T)] (a : ℝ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    OMA.S_mo_38422.signal a f (n / T) = fourierCoeff (⇑f) (-n) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ a, OMA.S_mo_38422.signal]
  simp only [smul_eq_mul, neg_neg, fourier_coe_apply, one_div]
  rw [Complex.real_smul]
  push_cast
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.out.ne'
  simp only
  congr 2
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T _ a f g h x
  have : f = g := by
    apply (fourierBasis (T := T)).repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr, ← neg_neg n, ← OMA.aux_sig, ← OMA.aux_sig, h]
  rw [this]
