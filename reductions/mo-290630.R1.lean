import OMAStatements.S_mo_290630

-- Reduction mo-290630.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_290630_R1

open OMA.S_mo_290630

def H1 : Prop := (∀ a b c : P, M (M a b) c = M a (M b c))

def H2 : Prop := (∀ a b : P, (∃! c, A a b c) ↔ a.val + b.val ≤ 1)

def H3 : Prop := (∃ a b : P, ¬ ∃ c, A a b c)

def H4 : Prop := (∀ a b c : P, A a b c ↔ A b a c) ∧ (∀ a b c d : P, (∃ t, A a b t ∧ A t c d) ↔ (∃ u, A b c u ∧ A a u d)) ∧ (∀ x y z w : P, A y z w → A (M x y) (M x z) (M x w))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_290630.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_290630_R1
