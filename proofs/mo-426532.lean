import OMAStatements.S_mo_426532

namespace MO426532

open CategoryTheory Limits Opposite

universe u₁ u₂ u₃ u₄ v w

theorem sol : type_of% @OMA.S_mo_426532.main.{u₁, u₂, u₃, u₄, v, w} := by
  intro C _ D _ J _ _ L R a I X hF hX
  have e : ∀ i, coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i)) :=
    fun i => a.compCoyonedaIso.app (op (X i))
  constructor
  · intro hR i
    haveI := hR
    exact preservesColimitsOfShape_of_natIso (e i).symm
  · intro h
    haveI : ∀ i, PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) := fun i => by
      haveI := h i
      exact preservesColimitsOfShape_of_natIso (e i)
    constructor
    intro K
    constructor
    intro c hc
    constructor
    exact hF.jointlyReflectsColimit (c := R.mapCocone c)
      (fun i => isColimitOfPreserves (R ⋙ coyoneda.obj (op (X i))) hc)

end MO426532

theorem OMA.solution : type_of% @OMA.S_mo_426532.main := MO426532.sol
