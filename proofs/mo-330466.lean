import OMAStatements.S_mo_330466

open Function

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hd hc
  constructor
  · intro h i j u v hu hv huv
    constructor
    · intro hadj
      by_contra hij
      exact (h i j hij u hu v hv) hadj
    · rintro rfl
      exact hc i hu hv huv
  · intro h i j hij u hu v hv hadj
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp (hd hij) hu hv
    exact hij ((h i j u v hu hv huv).mp hadj)
