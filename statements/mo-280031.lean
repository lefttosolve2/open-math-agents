import Mathlib

/-! Source: https://mathoverflow.net/questions/280031 -/

namespace OMA.S_mo_280031

open Finset

/-- One finite local criterion for the bounded versions. The search is over
nonzero vectors in the integral box, and a single modulus, given explicitly
in terms of the coefficients and the box, suffices. The pointwise form below
gives the equivalence of the corresponding existence problems for both forms. -/
theorem main : ∀ (n : ℕ) (a : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : ℤ) (_ : 0 ≤ B) (x : Fin n → ℤ) (_ : ∀ i, |x i| ≤ B),
    ((∑ i, a i * x i) = 0 ↔ (1 + B * ∑ i, |a i|) ∣ ∑ i, a i * x i) ∧
    ((∑ i, ∑ j, A i j * x i * x j) = 0 ↔
      (1 + B ^ 2 * ∑ i, ∑ j, |A i j|) ∣ ∑ i, ∑ j, A i j * x i * x j) := by sorry

end OMA.S_mo_280031
