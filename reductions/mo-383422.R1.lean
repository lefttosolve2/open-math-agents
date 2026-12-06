import OMAStatements.S_mo_383422

-- Reduction mo-383422.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_383422_R1

open OMA.S_mo_383422

def H1 : Prop := (∀ a b : ℂ, (fib a b).Nonempty ∧ ∃ p : V, F a p ≠ b)

def H2 : Prop := (∀ a b : ℂ, (a,b) ≠ (0,0) → ∀ p ∈ fib a b,
 (2*p.1*p.2.1 ≠ 0 ∨ p.1^2 ≠ 0 ∨ a ≠ 0))

def H3 : Prop := (∀ a b : ℂ, IsPathConnected (fib a b))

def H4 : Prop := ((∃ p ∈ fib 0 0, p.2.1 ≠ 0) ∧ ∀ p : V, p.2.1 ≠ 0 →
 F 0 p = p.2.1*p.1^2 ∧ (p ∈ fib 0 0 ↔ p.1 = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_383422.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_383422_R1
