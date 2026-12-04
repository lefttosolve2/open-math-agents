import OMAStatements.S_mo_397320

-- Credit: @Oceanswave

/-!
Proof of `mo-397320`: Every finite tree `G` on a finite vertex type `V` satisfies
`G.edgeFinset.card + 1 = Fintype.card V`, directly by `SimpleGraph.IsTree.card_edgeFinset`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
