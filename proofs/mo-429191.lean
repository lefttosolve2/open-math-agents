import OMAStatements.S_mo_429191

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  let F : Sieve X → Set (Σ Y : C, Y ⟶ X) := fun S => {p | S p.2}
  apply small_of_injective (f := F)
  intro S T he
  apply Sieve.ext
  intro Y f
  exact Set.ext_iff.mp he ⟨Y,f⟩
