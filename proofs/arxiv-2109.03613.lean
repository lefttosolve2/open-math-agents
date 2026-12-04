import OMAStatements.S_arxiv_2109_03613
import Mathlib


open OMA.S_arxiv_2109_03613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _ a b u z hda hdb hca hcb
  have h1 := ((hda.hasFDerivAt.add_const 1).pow 2).const_mul A
  have h2 := ((hdb.hasFDerivAt.add_const 1).pow 2).const_mul (1 / 2 : ℝ)
  have h3 := hda.hasFDerivAt.const_mul (3 : ℝ)
  have hh := ((h1.add h2).sub_const (3 / 2 : ℝ)).sub h3
  have e : fderiv ℝ (densityCorrection A a b) z = A • ((2 : ℕ) • (a z + 1) ^ (2 - 1)) • fderiv ℝ a z +
      (1 / 2 : ℝ) • ((2 : ℕ) • (b z + 1) ^ (2 - 1)) • fderiv ℝ b z - (3 : ℝ) • fderiv ℝ a z := hh.fderiv
  unfold materialDeriv at hca hcb ⊢
  rw [e]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold densityCorrection effectivePressure
  push_cast
  linear_combination (2 * A * (a z + 1) - 3) * hca + (b z + 1) * hcb
