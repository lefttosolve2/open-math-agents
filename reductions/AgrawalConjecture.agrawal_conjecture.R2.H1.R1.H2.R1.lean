import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1
import Mathlib

/-!
# Step `Agrawal…R2.H1.R1.H2.R1`: split the small-modulus range `4 < r ≤ 8` from the tail

`H2` of that reduction is the **large-modulus** counterpart of round 615's `r ≤ 4` case:

    ∀ n r, … → n.Coprime r → 4 < r → (polynomial-ideal hypothesis) → (n² : ZMod r) = 1

The split is at `r = 8`:

* `H1` — `4 < r ≤ 8`, so `r ∈ {5, 6, 7, 8}`. Four concrete moduli, each with a definite ring `ZMod r` (five, six,
  seven, eight are respectively a prime field, a non-field, a prime field, and a non-field). The polynomial-ideal
  hypothesis can be checked modulus by modulus.
* `H2` — `8 < r`. The general tail, where the conclusion must follow from the hypothesis for arbitrary large `r`.

The halves are nonempty, disjoint and exhaustive under `0 < r` and `4 < r`. This is the same *finite-small-range
versus tail* division as round 615's `r ≤ 4` split, applied one level up: together the two files cover `r ≤ 4`
(round 615) and `4 < r ≤ 8` (here), leaving `8 < r` as the open tail.

`main` supplies the case by `by_cases` on `r ≤ 8`.
-/

-- Reduction AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H2.R1 of step
-- AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1_H2_R1

/-- The moduli `5 ≤ r ≤ 8`. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r → n.Coprime r → 4 < r → r ≤ 8 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ r - 1} : Set _))
        ((Polynomial.X - 1) ^ (n / p))
      = Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ r - 1} : Set _))
        (Polynomial.X ^ (n / p) - 1)) →
    (n ^ 2 : ZMod r) = 1

/-- The tail `8 < r`. -/
def H2 : Prop :=
  ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r → n.Coprime r → 8 < r →
    (∀ p : ℕ, p.Prime → p ∣ n →
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ r - 1} : Set _))
        ((Polynomial.X - 1) ^ (n / p))
      = Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ r - 1} : Set _))
        (Polynomial.X ^ (n / p) - 1)) →
    (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 n r hn hnp hsq hr0 hcop hr4
  by_cases h : r ≤ 8
  · exact h1 n r hn hnp hsq hr0 hcop hr4 h
  · exact h2 n r hn hnp hsq hr0 hcop (by omega)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1_H2_R1
