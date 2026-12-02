import OMAStatements.S_mo_96346

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  letI := adj.rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (r ⋙ G) := comp_preservesFiniteLimits r G
  constructor
  · intro h
    let iso : r ⋙ G ≅ (((r ⋙ G) ⋙ l) ⋙ r) :=
      NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (adj.unit.app (G.obj (r.obj X))) (h X))
        (by intro X Y f; exact adj.unit.naturality (G.map (r.map f)))
    letI := preservesFiniteLimits_of_natIso iso
    exact preservesFiniteLimits_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r
  · intro hl
    exact comp_preservesFiniteLimits _ _
