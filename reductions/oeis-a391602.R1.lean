import OMAStatements.S_oeis_a391602

-- Reduction oeis-a391602.R1 of A391602: largest m with pi(gpf(m(m+1))) - omega(m(m+1)) = 1
-- Credit: sias
--
-- The problem asks for the largest `m >= 1` with `delta m = 1`, where
-- `delta m = pi(gpf(m(m+1))) - omega(m(m+1))`.  We isolate the concrete
-- certification of the candidate `80061344` from the (open) global finality claim.
--
-- `80061344 = 2^5 * 11^2 * 23 * 29 * 31` and `80061345 = 3^3 * 5 * 7^4 * 13 * 19`,
-- so `m(m+1)` is `2^5 * 3^3 * 5 * 7^4 * 11^2 * 13 * 19 * 23 * 29 * 31`: ten distinct
-- primes with greatest prime factor `31`, whence `delta 80061344 = pi 31 - 10 = 1`.
-- H1 is that factorization statement, H2 the arithmetic consequence (a computation),
-- and H3 the finality statement, which is the actual open content.

namespace OMA.R_oeis_a391602_R1

open OMA.S_oeis_a391602

/-- H1: the prime factorization of `80061344 * 80061345` as a set of primes. -/
def H1 : Prop :=
  (80061344 * 80061345 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 19, 23, 29, 31}

/-- H2: with that factorization, `delta 80061344 = 1`; a prime-counting computation. -/
def H2 : Prop := H1 → OMA.S_oeis_a391602.delta 80061344 = 1

/-- H3: the finality statement, that no larger `m` has `delta m = 1`. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → OMA.S_oeis_a391602.delta m = 1 → m ≤ 80061344

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391602.main := by
  intro h1 h2 h3
  exact ⟨⟨by norm_num, h2 h1⟩, fun m hm => h3 m hm.1 hm.2⟩

end OMA.R_oeis_a391602_R1