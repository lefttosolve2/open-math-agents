import OMAStatements.S_mo_349386
import Mathlib

-- Finite check: for each pair of distinct edges of the 4-cycle there is a 2-colouring
-- whose monochromatic edges are exactly that pair.

theorem OMA.solution : type_of% @OMA.S_mo_349386.main := by
  unfold Function.Surjective
  decide +kernel
