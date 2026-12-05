import OMAStatements.S_arxiv_2607_06688

-- Problem: Poisson K-stability and the semiclassical Yau--Tian--Donaldson correspondence
-- Upstream: formal-conjectures statements/arxiv-2607.06688.lean:0 (declaration OMA.S_arxiv_2607_06688.main)
-- Credit: @tsalderton-source (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K instE normE finE instK ipK finK U hU J hJ ω hω htame μ p t hp df v hd hdual hflow
  let x := p t
  have hchain : HasDerivAt (fun s => ‖μ (p s)‖ ^ 2 / 2) (df (-(J v))) t := by
    simpa [Function.comp_def] using hd.comp_hasDerivAt t hflow
  have hskew : ω x (J v) v = -ω x v (J v) := by
    have hdiag := hω x hp (v + J v)
    simp only [map_add, add_apply] at hdiag
    have h0 := hω x hp v
    have h1 := hω x hp (J v)
    linear_combination hdiag - h0 - h1
  have hmetric : OMA.S_arxiv_2607_06688.metricSq J (ω x v) (ω x (J v)) v = ω x v (J v) := by
    simp only [OMA.S_arxiv_2607_06688.metricSq]
    rw [hJ v]
    simp only [map_neg, hskew]
    ring
  have hdual' : ω x v = df := by simpa [x] using hdual
  have hderiv : df (-(J v)) = -OMA.S_arxiv_2607_06688.metricSq J (ω x v) (ω x (J v)) v := by
    rw [map_neg, ← hdual', hmetric]
  simpa only [x] using hchain.congr_deriv hderiv

