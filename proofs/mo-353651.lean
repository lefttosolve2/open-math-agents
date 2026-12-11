import OMAStatements.S_mo_353651

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353651.main) := fun h =>
  let ⟨_, _, _, _, hne⟩ := @h (ULift ℚ) _ (Spec (.of (ULift ℚ))) (𝟙 _) inferInstance inferInstance inferInstance inferInstance (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  hne rfl
