import OMAStatements.S_mo_77434

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  dsimp only
  rw [h₁, h₂]
  have hcb : OMA.S_mo_77434.crossBlock x y z w c s u v =
      (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
    unfold OMA.S_mo_77434.crossBlock
    ring
  rw [hcb, hleft, hright]
  ring
