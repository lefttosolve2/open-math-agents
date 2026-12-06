import OMAStatements.S_mo_439077

-- Reduction mo-439077.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_439077_R1

open OMA.S_mo_439077

def H1 : Prop := (∀ (R S : Type) [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    [FiniteDimensional ℂ S] (f : R →ₐ[ℂ] S),
    (∀ W : Submodule ℂ S,
      (∀ r w, w ∈ W → f r * w ∈ W) → ∀ s w, w ∈ W → s * w ∈ W) →
    Function.Surjective f)

def H2 : Prop := (¬ Function.Surjective diagonal)

def H3 : Prop := (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V], Subsingleton V)

def H4 : Prop := (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ × RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ × RatFunc ℂ) V],
    Subsingleton V)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_439077.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_439077_R1
