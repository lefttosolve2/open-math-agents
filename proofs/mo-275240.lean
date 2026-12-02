import OMAStatements.S_mo_275240
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

-- Problem: two balanced signings (MathOverflow 275240)
-- Upstream: formal-conjectures statements/mo-275240.lean (declaration OMA.S_mo_275240.main)
-- Credit: @yhay81
-- The sign of a closed walk under the all-(-1) signing is (-1)^length, and closed walks in a
-- 2-colorable graph have even length (two_colorable_iff_forall_loop_even).

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  refine ⟨fun v p => by simp, fun h2 v p => ?_⟩
  rw [List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges]
  exact (SimpleGraph.two_colorable_iff_forall_loop_even.1 h2 v p).neg_one_pow
