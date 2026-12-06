import OMAStatements.S_mo_392206

-- Reduction mo-392206.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_392206_R1

open OMA.S_mo_392206

def H1 : Prop := ∀ (X I : Type) [Preorder I] (S : I → Set X) [∀ i, TopologicalSpace (S i)], (∀ x : X, ∃ i, x ∈ S i) →
    (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) →
    ∀ hS : Monotone S,
    (∀ (i j : I) (hij : i ≤ j), Continuous (Set.inclusion (hS hij))) →
    (∀ x, stageLimit S (pure x) x)

def H2 : Prop := ∀ (X I : Type) [Preorder I] (S : I → Set X) [∀ i, TopologicalSpace (S i)], (∀ (f g : Filter X) (x : X), f ≤ g → stageLimit S g x → stageLimit S f x)

def H3 : Prop := ∀ (X I : Type) [Preorder I] (S : I → Set X) [∀ i, TopologicalSpace (S i)], (∀ (f g : Filter X) (x : X), stageLimit S f x → stageLimit S g x →
      stageLimit S (f ⊔ g) x)

def H4 : Prop := ∀ (X I : Type) [Preorder I] (S : I → Set X) [∀ i, TopologicalSpace (S i)], (∀ (f : Filter X) (x : X), stageLimit S f x ↔
      ∃ (i : I) (y : S i), (y : X) = x ∧
        (∀ᶠ z in f, z ∈ S i) ∧ Filter.Tendsto (liftToStage y) f (𝓝 y))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_392206.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_392206_R1
