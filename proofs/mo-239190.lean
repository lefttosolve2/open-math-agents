import OMAStatements.S_mo_239190
import Mathlib

/-!
# Proof of mo-239190: group actions on principal groupoids

Source: https://mathoverflow.net/questions/239190
Credit: Tim Lantin (@timlantin)
AI-assisted: this proof was written with Claude (Anthropic).

(a) Example: the trivial groupoid on the discrete space `Multiplicative ℤ`
(`r = s = unit = id`), with `G = Multiplicative ℤ` acting by right translation.
(b) The criterion follows by unfolding the semidirect product.
-/

namespace OMA.P239190

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

/-- The trivial groupoid on a type: only units. -/
def triv (X : Type) : GroupoidData X X where
  r := id
  s := id
  unit := id
  mul a _ := a
  inv := id

theorem partA :
    ∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
        (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
        Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
        𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
        (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal := by
  letI t : TopologicalSpace (Multiplicative ℤ) := ⊥
  haveI : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have free : ∀ (g x : Multiplicative ℤ), MulOpposite.op g • x = x → g = 1 := by
    intro g x h
    have h' : x * g = x := h
    exact mul_eq_left.mp h'
  refine ⟨Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ, t, t, inferInstance,
    inferInstance, inferInstance, triv (Multiplicative ℤ), inferInstance, ?_, inferInstance,
    inferInstance, ?_, free, ?_, ?_, ?_⟩
  · refine ⟨?_, continuous_of_discreteTopology, continuous_of_discreteTopology,
      continuous_of_discreteTopology, Topology.IsEmbedding.id,
      continuous_of_discreteTopology.continuousOn, (Homeomorph.refl _).isLocalHomeomorph⟩
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => ⟨rfl, ?_⟩, fun _ _ _ _ _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    exact h
  · intro a _
    rfl
  · intro g
    exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  · rintro ⟨a, g⟩ h
    have hg : g = 1 := free g a h.symm
    subst hg
    rfl
  · intro F _ _ x hx
    refine subset_closure ⟨hx, ?_⟩
    rintro ⟨a, g⟩ h1 h2
    have h1' : a = x := h1
    subst h1'
    have hg : g = 1 := free g a h2
    subst hg
    rfl

theorem partB (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
    [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X)
    (hP : 𝒢.Principal) :
    ((semidirect G 𝒢).Principal ↔
      ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ) := by
  constructor
  · intro H g hg γ hγ
    have h := H (γ, g) hγ
    exact hg (congrArg Prod.snd h)
  · rintro H ⟨γ, g⟩ h
    have h' : 𝒢.r γ = MulOpposite.op g • 𝒢.s γ := h
    have hg : g = 1 := by
      by_contra hne
      exact H g hne γ h'
    subst hg
    rw [MulOpposite.op_one, one_smul] at h'
    have := hP γ h'
    show (γ, (1 : G)) = (𝒢.unit (𝒢.r γ), 1)
    rw [← this]

end OMA.P239190

theorem OMA.solution : type_of% @OMA.S_mo_239190.main :=
  ⟨OMA.P239190.partA, fun X A G _ _ _ _ _ 𝒢 _ _ hP _ _ => OMA.P239190.partB X A G 𝒢 hP⟩
