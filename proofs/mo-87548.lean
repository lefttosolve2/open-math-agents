import OMAStatements.S_mo_87548
import Mathlib

-- Binary trees with n internal nodes are counted by the Catalan numbers:
-- Mathlib's BinaryTree.treesOfNumNodesEq_card_eq_catalan.

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  intro n
  exact BinaryTree.treesOfNumNodesEq_card_eq_catalan n
