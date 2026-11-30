import OMAStatements.S_oeis_a063535

/-!
# A063535: splitting the set identity into its two inclusions

The target says that the primes `p k = Nat.nth Nat.Prime k` with `p(k+1)^2 < p k * p(k+2)` are
exactly the primes with `p(k+2) - 2*p(k+1) + p k > 0`. The two inclusions are of very different
weight, which is the point of this reduction.

H1 is the elementary direction, one AM-GM. Write `A = p k`, `B = p(k+1)`, `C = p(k+2)`. From
`(A - C)^2 >= 0` we get `4*A*C <= (A + C)^2`, and `B^2 < A*C` gives `(2*B)^2 < (A + C)^2`; both
`A + C` and `2*B` are nonnegative, so `2*B < A + C`, which is `0 < C - 2*B + A` over the integers.
In Lean: `nlinarith [sq_nonneg ((A : ℤ) - (C : ℤ))]` after casting `B^2 < A*C` to `ℤ`. So H1 is a
mechanical step; it is kept separate only because the file shape asks for two hypotheses.

H2 is the whole difficulty, and it is a statement about prime gaps. Put `g1 = B - A > 0` and
`g2 = C - B`. Then

  `B^2 < A*C  <=>  (A + g1)^2 < A*(A + g1 + g2)  <=>  g1^2 < A*(g2 - g1)`,

so H2 says: for consecutive primes, `g2 > g1` forces `g1^2 < A*(g2 - g1)`. Since `g2 > g1` with
both even (A > 2), `g2 - g1 >= 2`, so `g1 < sqrt(2*A)` is more than enough; that is a Legendre/
Cramer-type prime-gap bound (`g1 <= sqrt(2*A)` for every consecutive pair would already imply
Legendre's conjecture), and no such bound is known. Conversely a counterexample to H2 needs a
consecutive prime triple with `g1 >= sqrt(2*A)` and a strictly larger following gap; none is known,
and the OEIS entry reports a check of all triples below 10^8. So H2 is the open core and should be
attacked with gap statistics, not with algebra.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a063535_R1

/-- The elementary inclusion: `B^2 < A*C` implies `A + C > 2*B` (AM-GM), for consecutive primes. -/
def H1 : Prop :=
  ∀ k : ℕ,
    Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2) →
      (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ) +
        (Nat.nth Nat.Prime k : ℤ)

/-- The hard inclusion, equivalent to the prime-gap bound `g1^2 < p k * (g2 - g1)` whenever the
second gap exceeds the first. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ) +
        (Nat.nth Nat.Prime k : ℤ) →
      Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  ext q
  constructor
  · rintro ⟨k, rfl, hk⟩
    exact ⟨k, rfl, h1 k hk⟩
  · rintro ⟨k, rfl, hk⟩
    exact ⟨k, rfl, h2 k hk⟩

end OMA.R_oeis_a063535_R1
