import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

private abbrev Z2 := Multiplicative (ZMod 2)

private def triv : GroupoidData Z2 Z2 := ⟨id, id, id, fun a _ => a, id⟩

private theorem partA : ∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
        (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
        Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
        𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
        (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal := by
  let _ : TopologicalSpace Z2 := ⊥
  have : DiscreteTopology Z2 := ⟨rfl⟩
  have hfree : FreeAction Z2 Z2 := by
    intro g x h
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    simpa using h
  have hsp : (semidirect Z2 triv).Principal := by
    rintro ⟨a, g⟩ h
    simp only [semidirect, triv, id, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    have hg : g = 1 := by
      have := h.symm
      simpa using this
    subst hg
    rfl
  refine ⟨Z2, Z2, Z2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    triv, inferInstance, ?_, inferInstance, inferInstance, ?_, hfree, ?_, hsp, ?_⟩
  · refine ⟨?_, continuous_id, continuous_id, continuous_id, Topology.IsEmbedding.id,
      continuous_fst.continuousOn, (Homeomorph.refl Z2).isLocalHomeomorph⟩
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_⟩
    · intro a b h
      exact ⟨rfl, h⟩
    · intro a
      rfl
  · intro a _
    rfl
  · intro g
    refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  · intro F _ _ x hx
    apply subset_closure
    refine ⟨hx, ?_⟩
    intro p hr hs
    have := hsp p (hr.trans hs.symm)
    rw [this, hr]

private theorem partB : ∀ (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
        [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X),
        𝒢.IsEtaleGroupoid → LocallyCompactSpace X → 𝒢.Principal → FreeAction G X →
        IsGroupoidAction G 𝒢 →
        ((semidirect G 𝒢).Principal ↔
          ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ) := by
  intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
  constructor
  · intro hS g hg γ hγ
    have := hS (γ, g) hγ
    exact hg (congrArg Prod.snd this)
  · rintro h ⟨γ, g⟩ hp
    change 𝒢.r γ = MulOpposite.op g • 𝒢.s γ at hp
    by_cases hg : g = 1
    · subst hg
      rw [MulOpposite.op_one, one_smul] at hp
      have := hP γ hp
      change (γ, (1 : G)) = (𝒢.unit (𝒢.r γ), 1)
      rw [← this]
    · exact absurd hp (h g hg γ)

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := ⟨partA, partB⟩
