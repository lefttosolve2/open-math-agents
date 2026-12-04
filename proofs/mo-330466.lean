import OMAStatements.S_mo_330466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hdisj hclique
  constructor
  · intro h i j u v hu hv hne
    constructor
    · intro hadj
      by_contra hij
      exact h i j hij u hu v hv hadj
    · intro hij
      subst hij
      exact hclique i hu hv hne
  · intro h i j hij u hu v hv hadj
    exact hij ((h i j u v hu hv (G.ne_of_adj hadj)).mp hadj)
