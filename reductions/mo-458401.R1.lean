import OMAStatements.S_mo_458401

-- Reduction mo-458401.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_458401_R1

open OMA.S_mo_458401

def H1 : Prop := ∀ (n : ℕ) [NeZero n] (G : Edges n), (orders n).length = n.factorial

def H2 : Prop := ∀ (n : ℕ) [NeZero n] (G : Edges n), Disjoint G (augmentation G)

def H3 : Prop := ∀ (n : ℕ) [NeZero n] (G : Edges n), tour (bestOrder G) ⊆ G ∪ augmentation G

def H4 : Prop := ∀ (n : ℕ) [NeZero n] (G : Edges n), ∀ H : Edges n, (∃ p, tour p ⊆ G ∪ H) → (augmentation G).card ≤ H.card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_458401.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_458401_R1
