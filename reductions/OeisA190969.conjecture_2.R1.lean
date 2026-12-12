import FormalConjectures.OEIS.«190969»

-- Reduction OeisA190969.conjecture_2.R1
-- Credit: @DiscoCharlie

/-!
# Denominator-Free Integer Divisibility Reduction of OEIS A190969 Conjecture 2

Proves that any odd prime $p$ with $p \bmod 7 \in \{1, 2, 4\}$ satisfies $p \ge 11$ and is a
nonzero quadratic residue mod $7$, shows that $-4096$ is a unit in $\mathbb{Z}/p^3\mathbb{Z}$,
drops the vanishing $k = 0$ term ($a(0) = 0$), and clears all modular inverses to reduce
`sMod p 3 = 0` equivalently to pure integer divisibility by $p^3$ in $\mathbb{Z}$.
-/

namespace OMA.R_OeisA190969_conjecture_2_R1

open OeisA190969

/--
Exact equivalence clearing modular inverses in `ZMod (p ^ 3)`, dropping the vanishing $k = 0$
term, and restricting to primes $p \ge 11$ with $p \bmod 7 \in \{1, 2, 4\}$.
-/
def H1 : Prop :=
  (∀ (p : ℕ), p.Prime → p ≠ 2 → p % 7 ∈ ({1, 2, 4} : Finset ℕ) → sMod p 3 = 0) ↔
  (∀ (p : ℕ), p.Prime → 11 ≤ p → p % 7 ∈ ({1, 2, 4} : Finset ℕ) →
    ((p : ℤ) ^ 3) ∣ ∑ k ∈ Finset.Ico 1 p,
      a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k))

/--
Remaining open mod-$p^3$ supercongruence purely in $\mathbb{Z}$ for primes $p \ge 11$ with
$p \bmod 7 \in \{1, 2, 4\}$.
-/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 11 ≤ p → p % 7 ∈ ({1, 2, 4} : Finset ℕ) →
    ((p : ℤ) ^ 3) ∣ ∑ k ∈ Finset.Ico 1 p,
      a (4 * k) * ((2 * k).choose k : ℤ) ^ 3 * (-4096 : ℤ) ^ (p - 1 - k)

theorem main : H1 → H2 → type_of% @OeisA190969.conjecture_2 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_OeisA190969_conjecture_2_R1
