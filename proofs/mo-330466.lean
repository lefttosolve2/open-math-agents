import OMAStatements.S_mo_330466

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C _ hClique
  constructor
  · intro hNoCross i j u v hu hv huv
    constructor
    · intro hAdj
      by_contra hij
      exact hNoCross i j hij u hu v hv hAdj
    · rintro rfl
      exact hClique i hu hv huv
  · intro hAdjIff i j hij u hu v hv hAdj
    exact hij ((hAdjIff i j u v hu hv (G.ne_of_adj hAdj)).mp hAdj)
