import OMAReductions.R_OeisA262880_conjecture_1_R1

-- Reduction OeisA262880.conjecture_1.R1.H2.R1 of step OeisA262880.conjecture_1.R1.H2
-- Split off the already-investigated coefficient pair (4,10).
namespace OMA.R_OeisA262880_conjecture_1_R1_H2_R1

open OMA.R_OeisA262880_conjecture_1_R1

def H1 : Prop := ∀ p ∈ OeisA262880.pairs1, p ≠ (4, 10) → ∀ n : ℕ, 128 < n →
    (∀ d : ℕ, 2 ≤ d → ¬d^6 ∣ 8*n+1) →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3

def H2 : Prop := ∀ n : ℕ, 128 < n →
    (∀ d : ℕ, 2 ≤ d → ¬d^6 ∣ 8*n+1) →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + 4*y^3 + 10*z^3

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R1.H2 := by
  intro h1 h2 p hp n hn hfree
  by_cases hpair : p = (4, 10)
  · subst p
    simpa using h2 n hn hfree
  · exact h1 p hp hpair n hn hfree

end OMA.R_OeisA262880_conjecture_1_R1_H2_R1
