import Mathlib

/-!
# p-adic logarithms with fixed precision

Source: https://mathoverflow.net/questions/391223
Credit: @tempico

Let p be prime and D, g, n positive integers, let A = g^n mod p^D, let
`log(p,a,D)` be the p-adic logarithm of a with precision D (pari/gp notation:
log(a+O(p^D))), and define dlog(p,g,A,D) = log(p,A,D) / log(p,g,D). The source
asks: is it true that dlog(p,g,A,D) mod p^(D-1) = n mod p^(D-1)? This file
states that claim, quantified over all tuples as the source does.

The p-adic logarithm. For a p-adic unit a, pari/gp computes log(a+O(p^D)) as
the Iwasawa logarithm: log(a) = log(a^(p-1)) / (p-1) for odd p, and
log(a) = log(a^2) / 2 for p = 2, where log(1+y) = y - y^2/2 + y^3/3 - ... is
the Mercator series (convergent for v_p(y) >= 1, resp. v_2(y) >= 2). Both
branches are instances of the single formula
log(a) = L(a^(2(p-1)) - 1) / (2(p-1)), where L(y) is the Mercator series in y:
a^(2(p-1)) is congruent to 1 modulo p (resp. modulo 8) and log(u^2) = 2 log(u)
on 1 + pZ_p. Below, `plogSum` truncates L to its first 2*D terms; for a unit a
the tail is divisible by p^D, so `plog p a D` represents log(a+O(p^D)), the
p-adic logarithm with precision D, as a rational number. (Whenever
v_p(log(p,g,D)) = 1, the generic case, the conclusion does not even depend on
the chosen representative of the precision-D logarithms.)

Domain of the source formula. The source imposes no constraint on g, but the
formula itself requires: (i) g is a p-adic unit, i.e. p does not divide g,
since the p-adic logarithm of a non-unit is undefined (pari/gp stops with an
error), and A = g^n mod p^D is then a unit as well; and (ii) log(p,g,D) is
nonzero, since otherwise the quotient defining dlog(p,g,A,D) does not exist
(pari/gp stops with an error on the division). These two requirements, and
nothing else, are the hypotheses of the statement below. The second excludes
in particular g = 1; it says g^(p-1) is not congruent to 1 modulo p^D, so
for D = 1 it excludes every unit, the regime where the source's congruence
is vacuous anyway (mod p^0). In particular p = 2 is allowed and no condition
on v_p(g^(p-1) - 1) beyond the division's being defined is imposed, since
the source insists that its implementation works for arbitrary g.

The congruence. The claim dlog(p,g,A,D) mod p^(D-1) = n mod p^(D-1) is a
congruence between the rational dlog(p,g,A,D) and the integer n; it is written
here with the p-adic norm: padicNorm p (dlog - n) <= padicNorm p (p^(D-1)),
which says exactly v_p(dlog - n) >= D - 1 and also covers the case dlog = n.
For D = 1 it reads v_p(dlog - n) >= 0.

Per comments on the source page, in general one only gets
dlog(p,g,A,D) = n mod p^(D-r) with r = v_p(log g) >= 1, so the claim as
literally asked is expected to fail for tuples with r >= 2 (for example for
p = 2); the statement below stays with the source wording, unchanged.
-/

namespace OMA.S_mo_391223

/-- The Mercator series log(1+y) = y - y^2/2 + y^3/3 - ... at the argument
y = a^(2(p-1)) - 1, truncated to its first 2*D terms. -/
def plogSum (p a D : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (2 * D),
    ((-1 : ℚ) ^ j) * (((a : ℚ) ^ (2 * (p - 1)) - 1) ^ (j + 1)) / (j + 1)

/-- The p-adic logarithm with precision D, as a rational number:
log(p,a,D) = log(a+O(p^D)) in pari/gp notation, computed by the Iwasawa
branch log(a) = log(a^(2(p-1))) / (2(p-1)) (for odd p this is
log(a^(p-1))/(p-1), for p = 2 it is log(a^2)/2) with the series truncated at
2*D terms. For p prime and a a unit (p not dividing a), `plog p a D` agrees
with the p-adic logarithm of a modulo p^D; for a = 1 it is 0. -/
def plog (p a D : ℕ) : ℚ :=
  plogSum p a D / (2 * (p - 1))

/-- dlog(p,g,A,D) = log(p,A,D) / log(p,g,D): the discrete logarithm of A in
base g computed from the p-adic logarithms with precision D, as in the source
(where A = g^n mod p^D). -/
def dlog (p g A D : ℕ) : ℚ :=
  plog p A D / plog p g D

/-- The claim of the source: for every prime p and all positive integers
D, g, n with A = g^n mod p^D, the discrete logarithm
dlog(p,g,A,D) = log(p,A,D)/log(p,g,D) computed from the p-adic logarithms with
precision D satisfies dlog(p,g,A,D) = n mod p^(D-1), stated under exactly the
requirements that the formula be defined: g a p-adic unit, and a nonzero
denominator log(p,g,D). The conclusion is written as
padicNorm p (dlog - n) <= padicNorm p (p^(D-1)), i.e. v_p(dlog - n) >= D - 1. -/
theorem main : ∀ p : ℕ, p.Prime → ∀ D g n : ℕ, 0 < D → 0 < g → 0 < n →
    ¬ p ∣ g → plog p g D ≠ 0 →
    padicNorm p (dlog p g ((g ^ n) % p ^ D) D - (n : ℚ))
      ≤ padicNorm p ((p : ℚ) ^ (D - 1)) := by
  sorry

end OMA.S_mo_391223
