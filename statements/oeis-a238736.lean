import Mathlib

/-!
# Panda and Rout's conjecture on balancing Wieferich primes

Sources: https://oeis.org/A238736 and
https://math.ubbcluj.ro/~mathjour/fulltext/2018-1/dutta-patel-ray.pdf (section 1).

The balancing number `B n` is the coefficient of `√2` in
`(3 + 2√2)^n`, divided by 2. The unit `3 + 2√2` has norm 1 for the
binary quadratic form `x² - 2y²`.

The conjecture is that the only balancing Wieferich primes are
13, 31, and 1546463. For odd primes the defining condition is
`B (p - (8/p)) ≡ 0 (mod p²)`, with the Jacobi symbol `(8/p)`.
-/

namespace OMA.S_oeis_a238736

/-- The nth balancing number, computed in the ring of integers of ℚ(√2). -/
def balancingNumber (n : ℕ) : ℤ :=
  ((⟨3, 2⟩ : Zsqrtd 2) ^ n).im / 2

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p →
      ((p : ℤ) ^ 2 ∣ balancingNumber ((p : ℤ) - jacobiSym 8 p).toNat) ↔
        p = 13 ∨ p = 31 ∨ p = 1546463 := by
  sorry

end OMA.S_oeis_a238736
