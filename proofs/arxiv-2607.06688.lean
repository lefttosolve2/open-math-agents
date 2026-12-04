import OMAStatements.S_arxiv_2607_06688

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U hU J hJ ω hω htame μ p t hp df v hd hdual hflow
  have hskew : ω (p t) (J v) v = -ω (p t) v (J v) := by
    have hsum := hω (p t) hp (v + J v)
    simp only [map_add, add_apply, hω (p t) hp v,
      hω (p t) hp (J v), zero_add, add_zero] at hsum
    linarith
  refine (hd.comp_hasDerivAt t hflow).congr_deriv ?_
  simp only [← hdual, OMA.S_arxiv_2607_06688.metricSq, hJ v, map_neg, hskew]
  ring
