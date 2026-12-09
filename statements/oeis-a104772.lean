import Mathlib

/-!
# A104772: If n<=2 then n else (if n is odd then 2*a(n+1) else p*q, where n=p+q, p<=q, primes)

Source: https://oeis.org/A104772
Credit: @theopavlove

A104772 encodes the positive integers along the Goldbach decompositions of even numbers, and A104774
decodes them; the entry states that decoding inverts the encoding, `A104774(A104772(n)) = n` for every
positive n. That is the statement below. It is a conjecture: for odd `n` it needs a Goldbach
decomposition of `n + 1`, and for even `n = 2*k` it says the product of the least and the greatest
prime of `2*k` carries `2*k` without loss.

Faithfulness notes, checked against the entry.

* A020481(k) is the least prime `p` with `2*k - p` prime and A020482(k) the greatest such prime; the
  entry gives `a(2*k) = A020481(k) * A020482(k)` and `a(2*k - 1) = 2 * a(2*k)` for `k > 1`, with
  `a(1) = 1` and `a(2) = 2`. Below, `goldbachPrimes k` is the finite set of admissible `p`,
  `goldbachLo k` its least element and `goldbachHi k` the matching `2*k - p`. Both are read as 0 when
  there is no decomposition, the total extension the entry needs for a function on all of `Nat`.
* The odd case is `2 * a(n + 1)` with `n + 1` even, so it unfolds to `2 * goldbachProduct ((n+1)/2)`:
  A104772 is defined by cases on the parity, with no recursion.
* A104774: `a(1) = 1`, `a(2) = 2`, `a(3) = 0`, `a(4) = 4`; for `n > 4` even,
  `a(n) = a(n/2) - 1` when `a(n/2)` is nonzero and `a(n) = a(n/2)` when it is zero; for `n > 4` odd,
  `a(n) = p + q` when `n = p*q` with `p <= q` primes, and `a(n) = 0` otherwise. The semiprime case is
  `semiprimeSum n`, a sum over the admissible `p` (at most one, the smaller prime factor), so it is 0
  exactly when `n` is not an odd semiprime.
-/

namespace OMA.S_oeis_a104772

/-- The primes `p <= 2*k` such that `2*k - p` is prime: the Goldbach decompositions of `2*k`. -/
def goldbachPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 1)).filter (fun p => p.Prime ∧ (2 * k - p).Prime)

/-- A020481(k): the least prime `p` with `2*k - p` prime, read as 0 when there is none. -/
def goldbachLo (k : ℕ) : ℕ :=
  if h : (goldbachPrimes k).Nonempty then (goldbachPrimes k).min' h else 0

/-- A020482(k): the greatest prime `q` with `2*k - q` prime, namely `2*k - A020481(k)`. -/
def goldbachHi (k : ℕ) : ℕ := 2 * k - goldbachLo k

/-- `A020481(k) * A020482(k)`, the value the entry gives to `a(2*k)`. -/
def goldbachProduct (k : ℕ) : ℕ := goldbachLo k * goldbachHi k

/-- A104772: `a(1) = 1`, `a(2) = 2`, `a(2*k) = A020481(k) * A020482(k)` and
`a(2*k - 1) = 2 * a(2*k)`, written in terms of `goldbachProduct`. -/
def A104772 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 =>
      if (n + 3) % 2 = 0 then goldbachProduct ((n + 3) / 2)
      else 2 * goldbachProduct ((n + 4) / 2)

/-- The sum of the two prime factors of an odd semiprime `n` (smaller one first), and 0 when `n` is
not a product of two primes. -/
def semiprimeSum (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ (n / p).Prime ∧ p * (n / p) = n ∧ p ≤ n / p)).sum
    (fun p => p + n / p)

/-- A104774, the decoding of A104772. -/
def A104774 (n : ℕ) : ℕ :=
  if n ≤ 4 then (if n = 3 then 0 else n)
  else if n % 2 = 0 then
    let u := A104774 (n / 2)
    u - (if u = 0 then 0 else 1)
  else semiprimeSum n
termination_by n
decreasing_by omega

/-- The entry's claim that A104772 encodes the positive integers and A104774 decodes them:
`A104774(A104772(n)) = n` for every positive `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → A104774 (A104772 n) = n := by
  sorry

end OMA.S_oeis_a104772
