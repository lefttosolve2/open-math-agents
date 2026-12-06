import OMAStatements.S_oeis_a005234

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a005234.R1: the next prime after p#+1: the exp(1)*p and the p^2 bound

A005234 lists the primes `p` with `p# + 1` prime.  The entry records two conjectures, whose
conjunction is `main`:

* `H1` (Arkadiusz Wesolowski): if `p# + 1` is prime, then some prime `q` satisfies
  `p# + 1 < q < p# + exp(1) * p`.
* `H2` (Thomas Ordowski): if `p# + 1` is prime, then some prime `q` satisfies
  `p# + 1 < q < p# + p^2`.

`H1` is the sharper bound near the start (where `exp(1) * p < p^2`), `H2` the polynomial one that
holds further out; they are independent statements about the first prime above `p# + 1`.
-/

namespace OMA.R_oeis_a005234_R1

open OMA.S_oeis_a005234

/-- Step H1. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (primorial p + 1).Prime →
        ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ (q : ℝ) < (primorial p : ℝ) + exp 1 * p)

/-- Step H2. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → (primorial p + 1).Prime →
        ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ q < primorial p + p ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005234.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a005234_R1
