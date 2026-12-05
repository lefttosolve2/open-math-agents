import OMAStatements.S_mo_172189
import Mathlib

/-!
This is the closed graph theorem for Banach spaces, which Mathlib derives from the open mapping
theorem applied to the projection of the graph onto the source.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172189.main := by
  intro E F _ _ _ _ _ _ g hg
  exact g.continuous_of_isClosed_graph hg
