import OMAStatements.S_arxiv_2607_06688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _hU J hJ ω hω _htame μ p t hp df v hd hdual hflow
  have hc := hd.comp_hasDerivAt t hflow
  have hanti : ω (p t) (J v) v = -(ω (p t) v (J v)) := by
    have h := hω (p t) hp (v + J v)
    have h1 := hω (p t) hp v
    have h2 := hω (p t) hp (J v)
    simp only [map_add, ContinuousLinearMap.add_apply] at h
    linarith
  have hval : df (-(J v)) =
      -OMA.S_arxiv_2607_06688.metricSq J (ω (p t) v) (ω (p t) (J v)) v := by
    unfold OMA.S_arxiv_2607_06688.metricSq
    rw [← hdual, hJ v, map_neg, map_neg, hanti]
    ring
  rw [hval] at hc
  exact hc
