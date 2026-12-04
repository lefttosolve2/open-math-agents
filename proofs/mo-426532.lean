import OMAStatements.S_mo_426532
import Mathlib

/-!
# Proof of mo-426532: A colimit preservation test for a right adjoint

Source: https://mathoverflow.net/questions/426532
Statement PR #154223 by @marcusbuffett.

Proof outline:
Given `a : L ⊣ R`, `a.compCoyonedaIso` gives natural isomorphisms
`e i : coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i))` for each `i`.
- (→) If `R` preserves `J`-colimits, then `R ⋙ coyoneda.obj (op (X i))` preserves
  `J`-colimits by composition (`comp_preservesColimitsOfShape`), hence so does
  `coyoneda.obj (op (L.obj (X i)))` via `(e i).symm`.
- (←) Conversely, if each `coyoneda.obj (op (L.obj (X i)))` preserves `J`-colimits,
  then each `R ⋙ coyoneda.obj (op (X i))` preserves `J`-colimits via `e i`. For any
  colimit cocone `c` over `K : J ⥤ D`, `(coyoneda.obj (op (X i))).mapCocone (R.mapCocone c)`
  is isomorphic (via `Functor.mapCoconeMapCocone`) to `(R ⋙ coyoneda.obj (op (X i))).mapCocone c`
  and hence is a colimit cocone. Since `C` has `J`-colimits and `coyoneda.obj (op (X i))`
  preserves them and jointly reflects isomorphisms, `JointlyReflectIsomorphisms.jointlyReflectsColimit`
  concludes that `R.mapCocone c` is a colimit cocone.
-/

namespace OMA.P_mo_426532

open CategoryTheory Limits Opposite

universe u₁ u₂ u₃ u₄ v w

/-- Equivalence between `J`-colimit preservation by a right adjoint `R` and by
`coyoneda.obj (op (L.obj (X i)))` for a `J`-compact, jointly conservative family `X`. -/
lemma preservesColimitsOfShape_rightAdjoint_iff
    {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    {J : Type u₃} [Category.{w} J] [HasColimitsOfShape J C]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {I : Type u₄} (X : I → C)
    (hJRI : JointlyReflectIsomorphisms (fun i => coyoneda.obj (op (X i))))
    (hX : ∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (X i)))) :
    PreservesColimitsOfShape J R ↔
      ∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (L.obj (X i)))) := by
  let e (i : I) : coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i)) :=
    a.compCoyonedaIso.app (op (X i))
  constructor
  · intro _ i
    have := hX i
    exact preservesColimitsOfShape_of_natIso (e i).symm
  · intro hLX
    refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    have : ∀ i, PreservesColimit (K ⋙ R) (coyoneda.obj (op (X i))) := fun i =>
      (hX i).preservesColimit
    refine hJRI.jointlyReflectsColimit (fun i => ?_)
    have := hLX i
    have : PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) :=
      preservesColimitsOfShape_of_natIso (e i)
    exact IsColimit.ofIsoColimit
      (isColimitOfPreserves (R ⋙ coyoneda.obj (op (X i))) hc)
      (Functor.mapCoconeMapCocone c).symm

end OMA.P_mo_426532

theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C _ D _ J _ _ L R a I X hJRI hX
  exact OMA.P_mo_426532.preservesColimitsOfShape_rightAdjoint_iff a X hJRI hX
