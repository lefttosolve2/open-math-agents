import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1
import Mathlib

/-!
# Step `Agrawal…R2.H1.R1.H1.R1`: halve the small-modulus range `r ≤ 4`

`H1` of that reduction is a statement about **small moduli**:

    ∀ n r, 1 < n → ¬ n.Prime → Squarefree n → 0 < r → n.Coprime r → r ≤ 4 → (n² : ZMod r) = 1

The hypotheses `0 < r` and `r ≤ 4` together force `r ∈ {1, 2, 3, 4}` — a **four-element set**, not an interval. Splitting
at `r = 2` gives two halves of two:

* `H1` — `r ∈ {1, 2}`, i.e. `r ≤ 2`;
* `H2` — `r ∈ {3, 4}`, i.e. `2 < r`.

Both halves are nonempty and, together with the other hypotheses, reachable, so nothing is lost. The distinction is
worth making because the two halves behave differently in `ZMod r`: for `r = 2` the modulus is a field of
characteristic two, where `n² = 1` is equivalent to `n = 1`; for `r = 3` it is a field of odd characteristic; and for
`r = 4` it is not a field at all. So the three genuinely different ring structures are separated across the two
branches rather than handled at once.

`main` supplies the case by `by_cases` on `r ≤ 2`.
-/

-- Reduction AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H1.R1 of step
-- AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1_H1_R1

/-- The moduli `r ∈ {1, 2}`. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r →
    n.Coprime r → r ≤ 2 → (n ^ 2 : ZMod r) = 1

/-- The moduli `r ∈ {3, 4}`. -/
def H2 : Prop :=
  ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r →
    n.Coprime r → r ≤ 4 → 2 < r → (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 n r hn hnp hsq hr0 hcop hr4
  by_cases h : r ≤ 2
  · exact h1 n r hn hnp hsq hr0 hcop h
  · exact h2 n r hn hnp hsq hr0 hcop hr4 (by omega)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1_H1_R1
