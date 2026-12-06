import OMAStatements.S_mo_226616

-- Reduction mo-226616.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_226616_R1

open OMA.S_mo_226616

def H1 : Prop := (∀ X : Finset Point, (∃ a, axis X a) ↔ finiteTest X)

def H2 : Prop := (∀ (X : Finset Point) (a : Point), axis X a → along a (∑ x ∈ X, x))

def H3 : Prop := (∀ (X : Finset Point) (a b : Point), axis X a → axis X b → (∑ x ∈ X, x) ≠ 0 → along a b)

def H4 : Prop := (∀ (n : ℕ), n ≠ 0 → ∀ (p q : Fin n → Point) (ε : ℝ), (∀ i, ‖p i-q i‖ ≤ ε) →
      ‖mean p - mean q‖ ≤ ε ∧
      ∀ (u : Point), ‖u‖ = 1 → ⟪u, mean p⟫ = 0 → |⟪u, mean q⟫| ≤ ε) ∧ (∀ (n p q r : Point), rdot n n = 1 → equilateral p q r →
      (equilateral (proj n p) (proj n q) (proj n r) ↔ rdot p n = rdot q n ∧ rdot q n = rdot r n)) ∧ (∀ (n u v : Point), rdot n n = 1 → rdot u u = rdot v v → rdot u v = 0 →
      ((rdot (proj n u) (proj n u) = rdot (proj n v) (proj n v) ∧ rdot (proj n u) (proj n v) = 0) ↔
        rdot u n = 0 ∧ rdot v n = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_226616.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_226616_R1
