import Mathlib

namespace OMA.S_mo_115067

/-!
MathOverflow 115067: Necessary and sufficient conditions for a sum of idempotents to be idempotent
https://mathoverflow.net/questions/115067

Given a finite list of n × n idempotent complex matrices E₁, …, Eₖ,
their sum E₁ + ⋯ + Eₖ is idempotent if and only if all pairwise products
Eᵢ Eⱼ (with i ≠ j) are zero.
-/

theorem main :
    ∀ (n k : ℕ) (E : Fin k → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, E i * E i = E i) →
      ((∑ i, E i) * (∑ i, E i) = ∑ i, E i ↔ ∀ i j, i ≠ j → E i * E j = 0) := by
  sorry

end OMA.S_mo_115067
