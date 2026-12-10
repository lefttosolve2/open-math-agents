import OMAStatements.S_mo_451877
import Mathlib

/-!
Differentiate the marginal under the integral sign (dominated convergence), take the logarithm,
and rewrite the posterior integral as a density integral: the factor p x a cancels the
derivative of log (p y a), leaving the integral of p' x a divided by the marginal.
-/

open MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro A E _ _ _ μ p p' x s bound hs hmeas hint hmeas' hbint hbound hdiff hpos_ae hpos
  have hm : HasFDerivAt (OMA.S_mo_451877.marginal μ p) (∫ a, p' x a ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hint hmeas' hbound hbint hdiff
  rw [(hm.log hpos.ne').fderiv]
  have hxs : x ∈ s := mem_of_mem_nhds hs
  have hρm : AEMeasurable (fun a => ENNReal.ofReal (p x a)) μ :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [OMA.S_mo_451877.posterior, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ hρm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [hpos_ae, hdiff] with a ha hd
  rw [((hd x hxs).log ha.ne').fderiv, ENNReal.toReal_ofReal ha.le, smul_smul,
    mul_inv_cancel₀ ha.ne', one_smul]
