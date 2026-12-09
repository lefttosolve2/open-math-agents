# Prime obstructions to the form x² + y² + 125z²

For squarefree integers in the range $119<n\le211055$ with $n\equiv7\pmod8$, exactly 147 fail to be represented by this form. The largest is 211055. The proposed cutoff for all larger squarefree integers remains open. Moroz established representation for sufficiently large squarefree integers in this residue class. His Theorem 2 and Remark 2 give no numerical cutoff. [Moroz, *Astérisque* 209 (1992), p. 276](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

## Counting the primes a counterexample requires

Suppose $n\equiv7\pmod8$. A possible third coordinate $z$ must be odd and satisfy $125z^2\le n$. Let $P(n)$ contain each distinct prime $p\equiv3\pmod4$ that occurs to odd exponent in at least one residual $n-125z^2$ for these coordinates. Write $k=|P(n)|$.

| Hypotheses on an unrepresented integer | Lower bound |
| --- | --- |
| $n\ge210125=125\cdot41^2$ | $k\ge19$ |
| Same, and $n\equiv0\pmod3$ | $k\ge24$ |
| Same, and $n\equiv1\pmod3$ | $k\ge30$ |

These bounds apply to squarefree and nonsquarefree integers alike. For each odd $z$, the residual is 2 modulo 8. If it fails the sum-of-two-squares criterion, at least one prime congruent to 3 modulo 4 has odd exponent. The odd part of the residual is 1 modulo 4, so a second, distinct prime must also have odd exponent.

For $z=1,3,\ldots,41$ this gives at least 42 incidences between coordinates and primes. Each prime greater than 41 can occur in at most one of those rows. Among the smaller primes, reduction modulo 9 and 27 improves the count for 3 by accounting for the parity of its exponent. Summing the individual bounds gives the three rows of the table. [Main count](ResidualPrimeCount.lean) · [Finite incidence argument](TernaryObstructionCount.lean)

There is also a bound at every size. If $n$ is unrepresented, then

$$
 n < 125\big((2k+1)\operatorname{primorial}(k+1)\big)^2,
 \qquad n < 8000\cdot64^k .
$$

To see the first inequality, take $m=k+1$. Start an arithmetic progression at the product of the odd primes up to $m$ that do not divide $n$, and use twice the primorial of $m$ as its step. Its first $m$ coordinates avoid all obstruction primes up to $m$. Each larger prime can cover at most two coordinates, since a nonzero quadratic modulo a prime has at most two roots. With $k$ primes and $k+1$ coordinates, some coordinate has fewer than two obstructions. It must exceed the allowable range. [Size bounds](ResidualPrimePool.lean) · [Progression argument](ObstructionPrimes.lean)

## How far the first 21 coordinates can take the argument

Six distinct primes suffice to put one congruence obstruction in each of the 21 rows, and five cannot do it. If each row requires two actual primes of odd valuation, 19 distinct primes suffice on an entire arithmetic progression. Its residue and modulus are coprime, so Dirichlet’s theorem supplies arbitrarily large **prime** inputs with this same pattern. Every representation of these primes has $z\ge43$.

The progression also contains arbitrarily large represented integers whose **least** possible third coordinate is exactly 43. An explicit sum of two squares at $z=43$ starts this family. Increasing its first square coordinate by a multiple of the period preserves the congruences. Thus checking only the first 21 odd coordinates can require all 19 selected primes, even for inputs that have a representation. Other primes may occur in the residuals. [Sharp examples](TernarySharpCovers.lean) · [Prime inputs](PrimeCovers.lean)

## The 147 exceptions in the finite interval

The catalog's finite-coverage theorem supplies a representation for each eligible integer outside its list. The certificate here proves the missing direction, checking every admissible odd coordinate for all 147 listed numbers. At the endpoint $n=211055$, the 21 possible coordinates yield exactly 23 distinct obstruction primes in total. The theorem `last_odd_valuation_primes` identifies the full set. [Named exceptions](NamedExceptions.lean) · [Finite-coverage PR](https://github.com/lefttosolve2/open-math-agents/pull/234684)

The two proofs compose directly. With the [pinned finite proof](https://github.com/lefttosolve2/open-math-agents/blob/d552c2bcaa541a6cb0faf40b555ad219b850512d/proofs/oeis-a187054.R1.H3.R1.H1.lean) available as the Lean module `ForwardCertificate`, this checks the exact classification against the same list definition.

```lean
import NamedExceptions
import ForwardCertificate

open TernaryObstructions

example {n : ℕ} (lo : 119 < n) (hi : n ≤ 211055)
    (sf : Squarefree n) (mod8 : n % 8 = 7) :
    (¬ ∃ x y z : ℕ, n = x^2 + y^2 + 125*z^2) ↔ n ∈ namedExceptions :=
  classify_given_finite_coverage OMA.solution lo hi sf mod8
```

## Checking the package

From this directory, run the following commands using the pinned Lean toolchain. The final command prints the axioms used by the public theorems.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
