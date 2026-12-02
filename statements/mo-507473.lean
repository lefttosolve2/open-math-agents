import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Credit: @youbananapeel

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_507473

open Matrix

/-- B_n: the unit ball of self-adjoint n×n complex matrices w.r.t. the spectral norm. -/
abbrev B_n (n : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin n) ℂ // Matrix.IsHermitian A ∧ ‖A‖ ≤ 1}

/-- A(n, k) = B_n^k \ ([-1, 1] · (I, …, I)) --/
abbrev A_nk (n k : ℕ) : Type :=
  (Fin k → B_n n) \ {p : Fin k → B_n n | ∀ i, (p i : Matrix (Fin n) (Fin n) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)}

/-- The quotient space A(n,k)/U(n). -/
def QuotientSpace (n k : ℕ) : Type :=
  Quotient (by exact MulAction.orbitRel (Matrix.unitaryGroup (Fin n) ℂ) (A_nk n k))

/-- For each `n ≥ 2`, distinct `k₁ ≠ k₂` (with `k₁, k₂ ≥ 2`) yield non-homotopy-equivalent quotients `A(n, k) / U(n)`. -/
theorem main :
    ∀ (n k₁ k₂ : ℕ), 2 ≤ n → 2 ≤ k₁ → 2 ≤ k₂ → k₁ ≠ k₂ →
      ¬ Nonempty (ContinuousMap.HomotopyEquiv (QuotientSpace n k₁) (QuotientSpace n k₂)) := by
  sorry

end OMA.S_mo_507473