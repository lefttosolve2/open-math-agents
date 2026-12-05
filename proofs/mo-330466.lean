import OMAStatements.S_mo_330466

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hd hc
  constructor
  · intro h i j u v hu hv huv
    constructor
    · intro ha
      by_contra hij
      exact h i j hij u hu v hv ha
    · intro hij
      subst j
      exact hc i hu hv huv
  · intro h i j hij u hu v hv ha
    have huv : u ≠ v := by
      intro heq
      subst v
      exact Set.disjoint_left.mp (hd hij) hu hv
    exact hij ((h i j u v hu hv huv).mp ha)