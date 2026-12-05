import OMAStatements.S_arxiv_2607_06688
import Mathlib

open OMA.S_arxiv_2607_06688 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _hU J hJ ω hω _htame μ p t hp df v hd hdual hflow
  have h1 := hd.comp_hasDerivAt t hflow
  have hanti : ω (p t) (J v) v = - ω (p t) v (J v) := by
    have h2 := hω (p t) hp (v + J v)
    have h3 := hω (p t) hp v
    have h4 := hω (p t) hp (J v)
    simp only [map_add, ContinuousLinearMap.add_apply, h3, h4] at h2
    linarith
  have h5 : df (-(J v)) = -metricSq J (ω (p t) v) (ω (p t) (J v)) v := by
    rw [← hdual, map_neg]
    simp only [metricSq, hJ, map_neg, hanti]
    ring
  rw [← h5]
  exact h1
