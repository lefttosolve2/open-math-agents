import OMAStatements.S_mo_354622

open OMA.S_mo_354622
open scoped Manifold ContDiff

namespace OMA.P_mo_354622

instance : Unique (E 0) where
  default := 0
  uniq x := by
    ext i
    exact Fin.elim0 i

instance : ChartedSpace (E 0) PUnit := ChartedSpace.ofDiscreteTopology

noncomputable def presentation (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    ModelPresentation 0 PUnit := by
  letI : ChartedSpace (E 0) G := ChartedSpace.ofDiscreteTopology
  letI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  letI : Unique (DoubleQuotient (⊤ : Subgroup G) ⊥) :=
    { default := doubleQuotientMk ⊤ ⊥ (1 : G)
      uniq := fun x => Quotient.inductionOn x fun y =>
        congrArg Quotient.mk'' (Subsingleton.elim y (QuotientGroup.mk 1)) }
  exact
    { G := G
      dim := 0
      smooth := IsManifold.of_discreteTopology _
      lie :=
        { toIsManifold := IsManifold.of_discreteTopology _
          contMDiff_mul := contMDiff_of_discreteTopology
          contMDiff_inv := contMDiff_of_discreteTopology }
      H := ⊤
      Γ := ⊥
      compactH := by simpa using (isCompact_univ : IsCompact (Set.univ : Set G))
      discreteGamma := inferInstance
      simplyConnected := inferInstance
      freeGamma := fun γ _ _ => Subtype.ext (Subgroup.mem_bot.mp γ.property)
      identify := Homeomorph.homeomorphOfUnique _ _
      smoothProjection := contMDiff_of_discreteTopology }

end OMA.P_mo_354622

open OMA.P_mo_354622

theorem OMA.solution : type_of% @OMA.S_mo_354622.main := by
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  letI : Finite (Multiplicative (ZMod 2)) := by
    change Finite (ZMod 2)
    infer_instance
  refine ⟨0, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsManifold.of_discreteTopology _, presentation PUnit,
    presentation (Multiplicative (ZMod 2)), ?_⟩
  rintro ⟨f, _⟩
  letI : ChartedSpace (E 0) (Multiplicative (ZMod 2)) := ChartedSpace.ofDiscreteTopology
  change Diffeomorph 𝓘(ℝ, E 0) 𝓘(ℝ, E 0) PUnit (Multiplicative (ZMod 2)) ∞ at f
  have h : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    f.symm.toEquiv.injective (Subsingleton.elim _ _)
  change (0 : ZMod 2) = 1 at h
  exact zero_ne_one h
