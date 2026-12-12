import OMAStatements.S_mo_354622
import Mathlib

-- Problem: mo-354622
-- Upstream: https://mathoverflow.net/questions/354622
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_354622

open OMA.S_mo_354622
open scoped Manifold ContDiff

local instance pointCharts : ChartedSpace (E 0) PUnit :=
  ChartedSpace.ofDiscreteTopology

noncomputable def presentation (G : Type) [Group G] [Finite G] :
    ModelPresentation 0 PUnit := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  letI : ChartedSpace (E 0) G := ChartedSpace.ofDiscreteTopology
  letI : IsManifold 𝓘(ℝ, E 0) ∞ G := IsManifold.of_discreteTopology ∞
  let H : Subgroup G := ⊤
  let Γ : Subgroup G := ⊥
  letI : Subsingleton (G ⧸ H) := QuotientGroup.subsingleton_quotient_top
  letI : Subsingleton (DoubleQuotient H Γ) := by
    refine ⟨fun x y => Quotient.inductionOn₂ x y ?_⟩
    intro x y
    exact congrArg Quotient.mk'' (Subsingleton.elim x y)
  letI : Unique (DoubleQuotient H Γ) :=
    uniqueOfSubsingleton (doubleQuotientMk H Γ 1)
  exact {
    G := G
    dim := 0
    smooth := inferInstance
    lie := {
      toIsManifold := inferInstance
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
    H := H
    Γ := Γ
    compactH := Set.toFinite _ |>.isCompact
    discreteGamma := inferInstance
    simplyConnected := inferInstance
    freeGamma := fun γ _ _ => Subtype.ext (Subgroup.mem_bot.mp γ.property)
    identify := Homeomorph.homeomorphOfUnique _ _
    smoothProjection := contMDiff_of_subsingleton }

end OMA.Aux_mo_354622

open OMA.S_mo_354622 OMA.Aux_mo_354622 in
theorem OMA.solution : type_of% @OMA.S_mo_354622.main := by
  open scoped Manifold ContDiff in
  refine ⟨0, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, pointCharts, IsManifold.of_discreteTopology ∞,
    presentation PUnit, presentation (Multiplicative (ZMod 2)), ?_⟩
  rintro ⟨⟨e, _, _⟩, _⟩
  change PUnit ≃ Multiplicative (ZMod 2) at e
  have h := e.symm.injective (Subsingleton.elim
    (e.symm 1) (e.symm (Multiplicative.ofAdd (1 : ZMod 2))))
  exact (by decide : (0 : ZMod 2) ≠ 1) h
