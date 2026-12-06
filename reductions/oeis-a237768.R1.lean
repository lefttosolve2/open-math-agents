import OMAStatements.S_oeis_a237768

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237768.R1: π(n-p) a Sophie Germain prime: positivity and the complete value-one list

A237768 counts the primes `p < n` for which `π(n - p)` is a Sophie Germain prime.  The entry states
two conjectures (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: the count is positive for every `n > 4`.
* `H2`: the count is `1` only at the fifteen listed values of `n`.

`H2` says the list is complete; `H1` says the count never drops to zero.  A sequence can satisfy
either one without the other.
-/

namespace OMA.R_oeis_a237768_R1

open OMA.S_oeis_a237768

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → a n = 1 →
        n ∈ ({5, 12, 20, 21, 26, 27, 30, 31, 32, 60, 61, 68, 69, 80, 81} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237768.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237768_R1
