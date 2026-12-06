import OMAStatements.S_mo_98869

-- Reduction mo-98869.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_98869_R1

open OMA.S_mo_98869

def H1 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], (∃ m : (G → ℝ) →ₗ[ℝ] ℝ, (∀ f : G → ℝ, m f = (∑ x, f x) / Fintype.card G) ∧
        m (fun _ => 1) = 1 ∧ (∀ f : G → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
        ∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f)

def H2 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], (∀ m : (G → ℝ) →ₗ[ℝ] ℝ, m (fun _ => 1) = 1 →
        (∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f) →
          ∀ f : G → ℝ, m f = (∑ x, f x) / Fintype.card G)

def H3 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], ∀ W : Finset G, ∀ μ ν : G → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 → (∀ y, 0 ≤ ν y) →
        ∑ y, ν y = 1 →
          payoff W μ (fun _ => 1 / Fintype.card G) ≤
              payoff W (fun _ => 1 / Fintype.card G) (fun _ => 1 / Fintype.card G)

def H4 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], payoff W (fun _ => 1 / Fintype.card G) (fun _ => 1 / Fintype.card G) ≤
              payoff W (fun _ => 1 / Fintype.card G) ν

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_98869.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_98869_R1
