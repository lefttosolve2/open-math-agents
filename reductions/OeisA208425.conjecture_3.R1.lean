import FormalConjectures.OEIS.«208425»

-- Reduction OeisA208425.conjecture_3.R1
-- Credit: @DiscoCharlie

/-!
# Denominator-Clearing Equivalence for OEIS A208425 Conjecture 3 (Zhi-Wei Sun)

Discharges $p = 2$, proves $p \equiv 5 \pmod 6$ and
$\gcd\left(\binom{2(p+1)/3}{(p+1)/3}, p\right) = 1$ for every prime $p \ge 5$ with
$p \equiv 2 \pmod 3$, and clears the rational denominator to reduce `.num % p^2 = 0` equivalently
to the pure natural-number congruence
$\binom{2(p+1)/3}{(p+1)/3} \sum_{k < p} a(k) \equiv 2p \pmod{p^2}$.
-/

namespace OMA.R_OeisA208425_conjecture_3_R1

open OeisA208425

/--
Exact equivalence discharging $p = 2$, proving coprimality of $\binom{2(p+1)/3}{(p+1)/3}$ with $p$
for primes $p \equiv 5 \pmod 6$, and eliminating `ℚ` and `.num` in favor of a pure `ℕ` mod-$p^2$
congruence.
-/
def H1 : Prop :=
  (∀ (p : ℕ), p.Prime → p % 3 = 2 →
    ((∑ k ∈ Finset.range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0) ↔
  (∀ (p : ℕ), p.Prime → 5 ≤ p → p % 6 = 5 →
    (2 * (p + 1) / 3).choose ((p + 1) / 3) * (∑ k ∈ Finset.range p, a k) ≡ 2 * p [MOD p ^ 2])

/--
Remaining open supercongruence purely in $\mathbb{N}$: for every prime $p \ge 5$ with
$p \equiv 5 \pmod 6$, $\binom{2(p+1)/3}{(p+1)/3} \sum_{k < p} a(k) \equiv 2p \pmod{p^2}$.
-/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → p % 6 = 5 →
    (2 * (p + 1) / 3).choose ((p + 1) / 3) * (∑ k ∈ Finset.range p, a k) ≡ 2 * p [MOD p ^ 2]

theorem main : H1 → H2 → type_of% @OeisA208425.conjecture_3 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_OeisA208425_conjecture_3_R1
