import OMAStatements.S_mo_379804

-- Reduction mo-379804.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_379804_R1

open OMA.S_mo_379804

def H1 : Prop := ∀ {α : Type*} (A B C : Set (Set α)), (∀ X, X ∈ unionStar A B ↔ ∃ a ∈ A, ∃ b ∈ B, X = a ∪ b)

def H2 : Prop := ∀ {α : Type*} (A B C : Set (Set α)), unionStar A B = unionStar B A

def H3 : Prop := ∀ {α : Type*} (A B C : Set (Set α)), unionStar (unionStar A B) C = unionStar A (unionStar B C)

def H4 : Prop := ∀ {α : Type*} (A B C : Set (Set α)), unionStar A (B ∪ C) = unionStar A B ∪ unionStar A C ∧ unionStar A ∅ = ∅ ∧ unionStar ∅ A = ∅

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_379804.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_379804_R1
