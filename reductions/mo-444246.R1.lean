import OMAStatements.S_mo_444246

-- Reduction mo-444246.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_444246_R1

open OMA.S_mo_444246

def H1 : Prop := Function.Injective hex

def H2 : Prop := Function.Injective oct

def H3 : Prop := (∀ d, admissible 1 6 d ↔ ∃ i, hex i = d)

def H4 : Prop := (∀ d, admissible 2 8 d ↔ ∃ i, oct i = d) ∧ (∀ s, face hex s ↔ ∃ t ∈ central ∪ fans ∪ zigzags, s ⊆ t) ∧ (∀ s, face oct s ↔ ∃ t ∈ joined ∪ separated, s ⊆ t) ∧ (∀ s, s ∈ central ↔ face hex s ∧ s.card = 3 ∧ (∀ i ∈ s, i.val < 6)) ∧ (∀ s, s ∈ fans ↔ face hex s ∧ s.card = 3 ∧ (∃ v, ∀ i ∈ s, touches (hex i) v)) ∧ (∀ s, s ∈ zigzags ↔ face hex s ∧ s.card = 3 ∧ (∃ i ∈ s, 6 ≤ i.val) ∧
      ¬ (∃ v, ∀ i ∈ s, touches (hex i) v)) ∧ (∀ s, s ∈ joined ↔ face oct s ∧ s.card = 2 ∧ (∃ v, ∀ i ∈ s, touches (oct i) v)) ∧ (∀ s, s ∈ separated ↔ face oct s ∧ s.card = 2 ∧ ¬ (∃ v, ∀ i ∈ s, touches (oct i) v))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_444246.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_444246_R1
