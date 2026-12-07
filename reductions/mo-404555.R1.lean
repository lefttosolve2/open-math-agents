import OMAStatements.S_mo_404555

-- Reduction mo-404555.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_404555_R1

open OMA.S_mo_404555

def H1 : Prop := ∀ (V : Type*) [Fintype V] [DecidableEq V] (ρ : ℝ), (∑ η : Config V, productMass ρ η) = 1

def H2 : Prop := ∀ (V : Type*) [Fintype V] [DecidableEq V] (ρ : ℝ), (∀ σ : Equiv.Perm V, ∀ η : Config V, productMass ρ (η ∘ σ) = productMass ρ η)

def H3 : Prop := ∀ (V : Type*) [Fintype V] [DecidableEq V] (ρ : ℝ), (∀ x : V, (∑ η : Config V, productMass ρ η * coordinate ρ η x) = 0)

def H4 : Prop := ∀ (V : Type*) [Fintype V] [DecidableEq V] (ρ : ℝ), (∀ (w : Equiv.Perm V → ℝ) (x y : V),
      (∑ σ : Equiv.Perm V, w σ *
        ∑ η : Config V, productMass ρ η * (coordinate ρ η (σ x) * coordinate ρ η y)) =
      ρ*(1-ρ) * ∑ σ : Equiv.Perm V, w σ * (if σ x = y then 1 else 0)) ∧ (∀ (I : Type*) [Fintype I] (rate : I → ℝ) (σ : I → Equiv.Perm V) (n : ℕ),
      let L := jump rate (fun i (η : Config V) => η ∘ σ i);
      let Q := jump rate (fun i (x : V) => σ i x);
      L^n * coordinate ρ = coordinate ρ * (Qᵀ)^n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_404555.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_404555_R1
