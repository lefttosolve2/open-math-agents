import OMAStatements.S_mo_188687

open CategoryTheory

/-- Proof that the mate / canonical comparison morphism is an isomorphism whenever `Gₗ` and `F`
are fully faithful, since both `adjG.unit` and `adjF.counit` (as well as `θ.hom`) are
isomorphisms and functors preserve isomorphisms. -/
theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  infer_instance
