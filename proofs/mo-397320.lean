import OMAStatements.S_mo_397320
import Mathlib.Combinatorics.SimpleGraph.Acyclic

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ isTree
  exact SimpleGraph.IsTree.card_edgeFinset isTree
