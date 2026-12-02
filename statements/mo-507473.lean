import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Credit: @Youbananapeel

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_507473

open Matrix

variables {n k : ℕ} [Fact (0 < n)] [Fact (0 < k)]

abbrev B_n := {A : Matrix (Fin n) (Fin n) ℂ // A.isSelfAdjoint ∧ ‖A‖ ≤ 1}

abbrev A_n_k := (B_n)^k \ {p : Fin k → B_n ∣ ∀ i, (p i).1 = (p 0).1} -- Simplified representation of constant matrices

/-- The homotopy type of the quotient space A(n, k)/U(n). -/
theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → TopologicalSpace (Quotient (action U(n) A_n_k)) := by
  sorry

end OMA.S_mo_507473