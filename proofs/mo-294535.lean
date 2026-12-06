import OMAStatements.S_mo_294535

open CategoryTheory CategoryTheory.Limits

universe w

namespace OMA.X_mo_294535

theorem X1 {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : Sheaf K (Type w) ⥤ Sheaf J (Type w))
    [F.IsLeftAdjoint] [PreservesFiniteLimits F] (X : Type w) :
    Nonempty (F.obj ((constantSheaf K (Type w)).obj X) ≅
      (constantSheaf J (Type w)).obj X) := by
  have pK : PreservesFiniteLimits (constantSheaf K (Type w)) := by
    unfold constantSheaf; exact comp_preservesFiniteLimits _ _
  have pJ : PreservesFiniteLimits (constantSheaf J (Type w)) := by
    unfold constantSheaf; exact comp_preservesFiniteLimits _ _
  have aK : (constantSheaf K (Type w)).IsLeftAdjoint := inferInstance
  have aJ : (constantSheaf J (Type w)).IsLeftAdjoint := inferInstance
  let P : X → Type w := fun _ => PUnit
  let e : X ≅ ∐ P := (Equiv.sigmaPUnit X).symm.toIso ≪≫ (Types.coproductIso P).symm
  have hK : IsTerminal ((constantSheaf K (Type w)).obj PUnit) :=
    Types.isTerminalPUnit.isTerminalObj _ _
  have hJ : IsTerminal ((constantSheaf J (Type w)).obj PUnit) :=
    Types.isTerminalPUnit.isTerminalObj _ _
  have hF : IsTerminal (F.obj ((constantSheaf K (Type w)).obj PUnit)) := hK.isTerminalObj F _
  have hK1 := isColimitOfPreserves (constantSheaf K (Type w)) (colimit.isColimit (Discrete.functor P))
  have hK2 := isColimitOfPreserves F hK1
  have hJ1 := isColimitOfPreserves (constantSheaf J (Type w)) (colimit.isColimit (Discrete.functor P))
  let nat : (Discrete.functor P ⋙ constantSheaf K (Type w)) ⋙ F ≅
      Discrete.functor P ⋙ constantSheaf J (Type w) :=
    Discrete.natIso fun _ => hF.uniqueUpToIso hJ
  exact ⟨F.mapIso ((constantSheaf K _).mapIso e) ≪≫ hK2.coconePointsIsoOfNatIso hJ1 nat ≪≫
    (constantSheaf J _).mapIso e.symm⟩

end OMA.X_mo_294535

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  exact OMA.X_mo_294535.X1 J K F X
