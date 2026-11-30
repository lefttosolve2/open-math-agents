import Mathlib

/-!
# A coefficient obstruction to zeros of a multiaffine polynomial in a polydisk

MathOverflow: https://mathoverflow.net/questions/401492
Answer 402580 gives the necessary coefficient bound after normalizing to the
unit polydisk and observes that the condition is insufficient. The coefficients
are indexed by square-free monomials. Insufficiency already occurs with two
variables, even with a strict inequality in the coefficient bound.
-/

namespace OMA.S_mo_401492

open scoped BigOperators

def value {n : ℕ} (q : Finset (Fin n) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ I, q I * ∏ i ∈ I, z i

noncomputable def nonconstantMass {n : ℕ} (q : Finset (Fin n) → ℂ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, ‖q I‖

theorem main :
    (∀ (n : ℕ) (q : Finset (Fin n) → ℂ) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ < 1) → value q z = 0 → ‖q ∅‖ ≤ nonconstantMass q) ∧
    (∃ q : Finset (Fin 2) → ℂ, ‖q ∅‖ < nonconstantMass q ∧
      ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ < 1) → value q z ≠ 0) := by
  sorry

end OMA.S_mo_401492
