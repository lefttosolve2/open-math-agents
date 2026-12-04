import OMAStatements.S_mo_397320
import Mathlib

-- A finite tree has one more vertex than edges: SimpleGraph.IsTree.card_edgeFinset.

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
