import OMAStatements.S_arxiv_2303_15045

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hsub hatom hneg hconj hex
  refine Set.Subset.antisymm hsub ?_
  intro φ hφ
  clear hφ
  induction φ with
  | atom a => exact hatom a
  | neg φ ih => exact hneg φ ih
  | conj φ ψ ihφ ihψ => exact hconj φ ihφ ψ ihψ
  | ex m φ ih => exact hex m φ ih
