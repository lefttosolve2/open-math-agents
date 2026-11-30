import OMAStatements.S_mo_451877

open MeasureTheory Filter Set Topology OMA.S_mo_451877

theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro A E _ _ _ μ p p' x s bound hs hm hp hm' hb hbound hd hpos hmass
  have hD : HasFDerivAt (marginal μ p) (∫ a, p' x a ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hm hp hm' hbound hb hd
  rw [(hD.log hmass.ne').fderiv, posterior, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hmass.le,
    integral_withDensity_eq_integral_toReal_smul₀
      hp.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd, hpos] with a ha hpa
  rw [ENNReal.toReal_ofReal hpa.le, ((ha x (mem_of_mem_nhds hs)).log hpa.ne').fderiv,
    smul_smul, mul_inv_cancel₀ hpa.ne', one_smul]
