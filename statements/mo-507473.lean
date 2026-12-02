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

/-- B_n: the unit ball of self-adjoint n×n complex matrices w.r.t. the spectral norm --/
abbrev B_n := {A : Matrix (Fin n) (Fin n) ℂ // Matrix.IsHermitian A ∧ ‖A‖ ≤ 1}

/-- A(n, k) = (B_n)^k \ ([-1, 1] · (I, …, I)) --/
abbrev A_n_k := (B_n)^k \ {p : Fin k → B_n ∣ ∀ i, (p i).1 = (p 0).1}

/-- The homotopy type of the quotient A(n,k)/U(n). -/
theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∃ (space : TopologicalSpace), (∀ x y : space, x ≈ y ↔ ∃ u : Matrix.unitaryGroup (Fin n) ℂ, ∀ i : Fin k, (u • (A_n_k i)) ≈ (space i))) := by
  sorry

end OMA.S_mo_507473