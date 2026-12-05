import OMAStatements.S_arxiv_2109_03613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _hA a b u z ha hb h1 h2
  have ha' : HasFDerivAt a (fderiv ℝ a z) z := ha.hasFDerivAt
  have hb' : HasFDerivAt b (fderiv ℝ b z) z := hb.hasFDerivAt
  have hρ : HasFDerivAt (OMA.S_arxiv_2109_03613.densityCorrection A a b)
      ((2 * A * (a z + 1) - 3) • fderiv ℝ a z + (b z + 1) • fderiv ℝ b z) z := by
    have h := (((((ha'.add_const 1).pow 2).const_mul A).add
      (((hb'.add_const 1).pow 2).const_mul (1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)).sub
        (ha'.const_mul 3)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp
      ring
    · exact Filter.Eventually.of_forall fun w => rfl
  unfold OMA.S_arxiv_2109_03613.materialDeriv at h1 h2 ⊢
  rw [hρ.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    OMA.S_arxiv_2109_03613.densityCorrection, OMA.S_arxiv_2109_03613.effectivePressure]
  linear_combination (2 * A * (a z + 1) - 3) * h1 + (b z + 1) * h2
