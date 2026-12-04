import OMAStatements.S_mo_128231

-- Problem: mo-128231
-- Upstream: formal-conjectures statements/mo-128231.lean (declaration OMA.S_mo_128231.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |I x - I y| = |I(phi x) - I(phi y)| <= dist(phi x, phi y) <= dist x y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y hxy
  apply le_antisymm (h1 x y)
  have := h3 (φ x) (φ y)
  rw [h2, h2, show I x + c - (I y + c) = I x - I y by ring, hxy] at this
  exact this
