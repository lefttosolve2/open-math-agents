import Mathlib

/-!
# Is every odd prime $q$ of the form $x^2 + py^2$ for some prime $p < q$?

Source: https://mathoverflow.net/questions/437635
Credit: @crapimge

The source asks: for every odd prime $q \geq 3$, do there exist a prime $p < q$ and integers
$x$, $y$ such that $x^2 + p y^2 = q$? It notes that every prime $q \not\equiv -1 \pmod 3$ can be
written this way (Eisenstein integers together with a parity argument), and that the same game
for other small primes of class number one gives at least half of the odd primes. The question
is stated as the affirmative assertion.

The source's comments record that the literal claim fails at q = 5: the primes below 5 are 2 and 3,
and neither x^2 + 2y^2 nor x^2 + 3y^2 represents 5. So the statement formalized below is false as
the source poses it, and the open question is the version restricted to q > 5 (Will Jagy raised
this in the comments in January 2023). Once this statement lands, a disproof is a few lines.

Conventions:
* `2 < q` expresses that the prime `q` is odd: a prime is odd exactly when it is not `2`.
* `x` and `y` range over all integers, as in the source. `y = 0` gives no solution because
  `x ^ 2` is then a perfect square and `q` is prime, so nothing is lost.
-/

namespace OMA.S_mo_437635

/-- Every odd prime `q` is of the form `x ^ 2 + p * y ^ 2` for some prime `p < q` and
integers `x`, `y`. -/
theorem main : ∀ q : ℕ, q.Prime → 2 < q →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, (q : ℤ) = x ^ 2 + (p : ℤ) * y ^ 2 := by
  sorry

end OMA.S_mo_437635
