import OMAStatements.S_mo_492637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492637.main := by
  intro n k A C hA hc hC
  exact Finset.kruskal_katona hA hc hC
