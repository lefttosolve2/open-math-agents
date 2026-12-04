import OMAStatements.S_mo_496416

open OMA.S_mo_496416
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_496416.main := by
  intro C _ _ A hA
  have noHom (f : Over.mk (𝟙 A) ⟶ Over.mk (0 : A ⟶ A)) : False := by
    apply hA
    simpa using (Over.w f).symm
  constructor
  · rintro ⟨p⟩
    letI : Preadditive (Over A) := p
    exact noHom 0
  · intro D _ _
    rintro ⟨e⟩
    exact noHom (e.functor.preimage 0)
