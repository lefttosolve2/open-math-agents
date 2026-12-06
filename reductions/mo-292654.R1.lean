import OMAStatements.S_mo_292654

-- Reduction mo-292654.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_292654_R1

open OMA.S_mo_292654

def H1 : Prop := ∀ (R : Type*) [CommRing R] [Nontrivial R], (∀ f : R ≃ₗ[R] R, ∃! u : Rˣ, ∀ x, f x = ↑u * x)

def H2 : Prop := ∀ (R : Type*) [CommRing R] [Nontrivial R], (∀ u : Rˣ, ∃ f : R ≃ₗ[R] R, ∀ x, f x = ↑u * x)

def H3 : Prop := ∀ (R : Type*) [CommRing R] [Nontrivial R], (∀ f : R ≃ R, (∀ a x, f (a + x) = a + f x) ↔ ∃! b : R, ∀ x, f x = x + b)

def H4 : Prop := ∀ (R : Type*) [CommRing R] [Nontrivial R], (∀ f : R ≃ₗ[R] R, (∀ a x, f (a + x) = a + f x) ↔ ∀ x, f x = x) ∧ (∃ f : R ≃ R, (∀ a x, f (a + x) = a + f x) ∧ f 0 ≠ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_292654.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_292654_R1
