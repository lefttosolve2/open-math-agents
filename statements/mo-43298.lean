import Mathlib

namespace OMA.S_mo_43298

/-!
MathOverflow 43298: Commuting Matrices and the Weak Nullstellensatz
https://mathoverflow.net/questions/43298

Every finite family of pairwise commuting `n × n` complex matrices (`n ≥ 1`)
admits a common nonzero eigenvector.
-/

theorem main :
    ∀ (n k : ℕ), 1 ≤ n →
      ∀ (A : Fin k → Matrix (Fin n) (Fin n) ℂ),
        (∀ i j, A i * A j = A j * A i) →
        ∃ (v : Fin n → ℂ), v ≠ 0 ∧ ∀ i : Fin k, ∃ μ : ℂ, (A i).mulVec v = μ • v := by
  sorry

end OMA.S_mo_43298
