import OMAStatements.S_oeis_a329733

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a329733.R1: the record claim split into the two implications at each n

A329733(n) counts the strictly increasing sequences `n = b_1 < … < b_t = m` ending at `A329732(n)`
with a perfect cube as product. The claim is that `n` is a strict left-to-right maximum of that
count exactly when `n = 0` or `n` is an odd prime, stated as
`∀ n, (∀ k < n, a k < a n) ↔ (n = 0 ∨ (n.Prime ∧ n ≠ 2))`.

The two implications are different directions of information:

* `H1` (records only there): if every earlier value is smaller, then `n` is `0` or an odd prime. This
  is the exclusion direction: it says a composite `n` or `n = 2` always has an earlier index with at
  least as large a count.
* `H2` (records there): if `n = 0` or `n` is an odd prime, then `a n` exceeds every earlier value.
  This is the positive direction, and it is where the cube-product structure of the sequences has to
  be used.

`main` builds the pointwise `Iff` from the two implications at each `n`.
-/

namespace OMA.R_oeis_a329733_R1

open OMA.S_oeis_a329733

/-- A record index is 0 or an odd prime: the exclusion direction. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ k < n, a k < a n) → (n = 0 ∨ (n.Prime ∧ n ≠ 2))

/-- 0 and the odd primes are record indices: the existence direction. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 0 ∨ (n.Prime ∧ n ≠ 2)) → (∀ k < n, a k < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329733.main := by
  intro h1 h2 k
  exact ⟨h1 k, h2 k⟩

end OMA.R_oeis_a329733_R1
