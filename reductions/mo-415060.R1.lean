import OMAStatements.S_mo_415060

-- Reduction mo-415060.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_415060_R1

open OMA.S_mo_415060

def H1 : Prop := (∀ (inner : Set (Set ℕ)) (A B C : Set ℕ),
      A ∉ inner → B ∈ inner → C ∈ inner → A ⊆ B → Aᶜ ⊆ C →
      ∃ n, n ∈ B ∧ n ∈ C)

def H2 : Prop := ∀ (inner : Set (Set ℕ)) (A : Set ℕ)
      (matrix : Set ℕ → Set ℕ → Set ℕ → Prop),
      inner.Nonempty → A ∉ inner →
      (∀ x, (∀ y, ∃ z, matrix x y z) ↔ x = A) →
      (∀ x ∈ inner, (∀ y, ∃ z, matrix x y z) ↔
        (∀ y ∈ inner, ∃ z ∈ inner, matrix x y z)) →
      ∀ n : ℕ,
        (side matrix Set.univ (fun x => n ∈ x) ↔ n ∈ A)

def H3 : Prop := (side matrix Set.univ (fun x => n ∉ x) ↔ n ∉ A)

def H4 : Prop := side matrix inner (fun x => n ∈ x) ∧ side matrix inner (fun x => n ∉ x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_415060.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_415060_R1
