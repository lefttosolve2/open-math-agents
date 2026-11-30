import OMAStatements.S_arxiv_2006_11170

-- Problem: arxiv-2006.11170 (statement written in this run, statements/arxiv-2006.11170.lean)
-- Credit: @julianibarz

open ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ _ μ η _
  change mgf (fun x : ℝ => x - μ) (gaussianReal μ 1) η ≤ Real.exp (η ^ 2 / 2)
  have hmap : (gaussianReal μ 1).map (fun x : ℝ => x - μ) = gaussianReal 0 1 := by
    simpa only [sub_self] using (gaussianReal_map_sub_const (μ := μ) (v := 1) μ)
  simpa using (mgf_gaussianReal hmap η).le
