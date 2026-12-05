import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · letI τ : TopologicalSpace (Multiplicative ℤ) := ⊥
    haveI : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    refine ⟨Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ, τ, τ, inferInstance,
      inferInstance, inferInstance, ⟨id, id, id, fun a _ => a, id⟩, ?_⟩
    refine ⟨inferInstance, ?_, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
    · unfold GroupoidData.IsEtaleGroupoid GroupoidData.IsGroupoid
      refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩, continuous_of_discreteTopology,
        continuous_of_discreteTopology, continuous_of_discreteTopology, Topology.IsEmbedding.id,
        continuous_of_discreteTopology.continuousOn, ?_⟩
      · intro a b h
        exact ⟨rfl, h⟩
      · exact (Homeomorph.refl _).isLocalHomeomorph
    · intro a _
      rfl
    · intro g x h
      have h2 : x * g = x := h
      simpa using h2
    · intro g
      exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    · have hP : ∀ p : Multiplicative ℤ × Multiplicative ℤ, p.1 = p.1 * p.2 → p = (p.1, 1) := by
        rintro ⟨a, g⟩ h
        have h2 : a * g = a := h.symm
        have hg : g = 1 := by simpa using h2
        simp [hg]
      refine ⟨fun p h => hP p h, ?_⟩
      intro F _ _ x hx
      apply subset_closure
      refine ⟨hx, ?_⟩
      intro a h1 h2
      have h3 := hP a (h1.trans h2.symm)
      exact h3.trans (congrArg (fun z => (z, (1 : Multiplicative ℤ))) h1)
  · intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
    constructor
    · intro h g hg γ hγ
      have h2 := h (γ, g) hγ
      exact hg (congrArg Prod.snd h2)
    · rintro h ⟨γ, g⟩ hp
      by_cases hg : g = 1
      · subst hg
        have h1 : 𝒢.r γ = 𝒢.s γ := by
          have h2 : 𝒢.r γ = MulOpposite.op (1 : G) • 𝒢.s γ := hp
          simpa using h2
        show (γ, (1:G)) = (𝒢.unit (𝒢.r γ), 1)
        rw [← hP γ h1]
      · exact absurd hp (h g hg γ)
