import Mathlib

/-!
# A266214: Numbers n that are not coprime to the numerator of zeta(2*n)/(Pi^(2*n)).

Source: https://oeis.org/A266214
Credit: @trnorga

The entry defines a(n) as the n-th number that is not coprime to the numerator of
zeta(2*n)/Pi^(2*n). By the Euler formula zeta(2*n) = (-1)^(n+1) * B_(2*n) * (2*Pi)^(2*n)
/ (2*(2*n)!), that quotient equals (-1)^(n+1) * 2^(2*n-1) * B_(2*n) / (2*n)!, so its
numerator (in absolute value) is the numerator of
2^(2*n-1) * B_(2*n) / (2*n)!; the entry states this equivalence explicitly
(see the comment quoting Beedassy in A046988) and the Mathematica program uses
Numerator[Zeta[2n]/Pi^(2n)] directly.

Chris Boyd's conjecture, stated in the Comments section of A266214:

  Conjecture 2: The corresponding GCDs are powers of 2.

i.e. if n is a term, then gcd(n, numerator of zeta(2*n)/Pi^(2*n)) is a power of 2.
For n that are not terms that gcd equals 1 = 2^0, so the claim is the same as: for
every n >= 1 the gcd of n with the numerator is a power of 2. That is the statement
below; the exponent k is existentially quantified over the natural numbers.

Only Conjecture 2 is stated. Conjecture 1 of the entry (a(n) = 2*A072823(n+1)) is a
different claim and is not asserted here.

Numerical check (out of band): computing B_(2*n) from the recurrence
sum_{k=0}^{m} binom(m+1,k) * B_k = 0, the terms n <= 250 with
gcd(n, numerator) > 1 are exactly 14, 22, 26, 28, 30, 38, 42, 44, 46, 50, 52, 54, ...,
matching the DATA line of A266214 (all 58 listed terms agree), and for every
n <= 250 that gcd is one of 2, 4, 8 - never a number with an odd prime factor.
The entry records the same check for n <= 10000.
-/

namespace OMA.S_oeis_a266214

/-- The numerator of zeta(2*n)/Pi^(2*n) = (-1)^(n+1) * 2^(2*n-1) * B_(2*n) / (2*n)!,
as an integer (Bernoulli numbers of Mathlib, B_0 = 1, B_1 = -1/2). -/
def zetaNum (n : ℕ) : ℤ :=
  ((2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / (Nat.factorial (2 * n) : ℚ)).num

/-- The gcd of n with the absolute value of the numerator of zeta(2*n)/Pi^(2*n). -/
def g (n : ℕ) : ℕ := Nat.gcd n (zetaNum n).natAbs

/-- Boyd's Conjecture 2: all these gcds are powers of 2. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, g n = 2 ^ k := by
  sorry

end OMA.S_oeis_a266214
