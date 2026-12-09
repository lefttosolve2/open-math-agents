import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · let G := Equiv.Perm Bool
    letI : TopologicalSpace G := ⊥
    haveI : DiscreteTopology G := ⟨rfl⟩
    let instAct : MulAction Gᵐᵒᵖ G :=
      { smul := fun g x => x * g.unop
        one_smul := fun x => mul_one x
        mul_smul := fun g h x => by
          show x * (g * h).unop = (x * h.unop) * g.unop
          rw [MulOpposite.unop_mul, mul_assoc] }
    let 𝒢 : GroupoidData G G :=
      { r := id
        s := id
        unit := id
        mul := fun a _ => a
        inv := id }
    have hGroupoid : 𝒢.IsGroupoid :=
      ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => ⟨rfl, h⟩, fun _ _ _ _ _ => rfl,
       fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    have hEtale : 𝒢.IsEtaleGroupoid :=
      ⟨hGroupoid, continuous_of_discreteTopology, continuous_of_discreteTopology,
       continuous_of_discreteTopology, Topology.IsEmbedding.id,
       continuous_of_discreteTopology.continuousOn,
       (Homeomorph.refl G).isLocalHomeomorph⟩
    have hPrincipal : 𝒢.Principal := fun _ _ => rfl
    have hFree : FreeAction G G := fun g x hx =>
      mul_left_cancel ((show x * g = x from hx).trans (mul_one x).symm)
    have hAct : IsGroupoidAction G 𝒢 := fun _ =>
      ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
       fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    have hSemiPrincipal : (semidirect G 𝒢).Principal := by
      rintro ⟨a, g⟩ h
      exact Prod.ext rfl (hFree g a h.symm)
    have hSemiEss : (semidirect G 𝒢).EssentiallyPrincipal := by
      intro F _ _ x hx
      exact subset_closure ⟨hx, fun a hr hs => by
        have ha := hSemiPrincipal a (hr.trans hs.symm)
        simpa [hr] using ha⟩
    exact ⟨G, G, G, ⊥, ⊥, inferInstance, instAct, instAct, 𝒢,
      ⟨⟨Equiv.swap true false, 1, by decide⟩⟩,
      hEtale, inferInstance, inferInstance, hPrincipal, hFree, hAct, hSemiPrincipal, hSemiEss⟩
  · intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
    constructor
    · exact fun hSP g hg γ hEq => hg (congrArg Prod.snd (hSP (γ, g) hEq))
    · intro hNo ⟨γ, g⟩ hEq
      have hg : g = 1 := by
        by_contra hne
        exact hNo g hne γ hEq
      subst hg
      exact Prod.ext (hP γ (by simpa [semidirect] using hEq)) rfl
