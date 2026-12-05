import Mathlib

/-!
# `p` does not divide the class number of `ℚ(√-p)` for primes `p ≡ 3 (mod 4)`

Source: https://mathoverflow.net/questions/479462
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 479462, 2024). For a prime `p ≡ 3 (mod 4)` let `h` be the class number of
the imaginary quadratic field `ℚ(√-p)`. The analytic class number formula gives `h < p`, so
`p ∤ h`. The asker wants a purely algebraic proof of `p ∤ h` that avoids inequalities for class
numbers, and sketches reformulations through class field theory and Kummer theory over `ℚ(ζₚ)`.

`main` states the claim whose proof is sought: for every prime `p` with `p % 4 = 3` and every
quadratic number field `K` containing a square root of `-p`, the prime `p` does not divide the
class number of `K`. Any proof of `main` settles the claim. A disproof is a prime `p ≡ 3 (mod 4)`
such that `p` divides the class number of `ℚ(√-p)`.

Conventions:
* `K` is a number field with `Module.finrank ℚ K = 2` containing some `x` with `x² = -p`. Since
  `-p` is not a square in `ℚ`, `x ∉ ℚ`, so `K = ℚ(x)`, and these fields are exactly the copies of
  `ℚ(√-p)` up to isomorphism.
* `NumberField.classNumber K` is the order of the class group of the ring of integers of `K`.
* The case `p = 3` is included: `ℚ(√-3)` has class number `1`.
-/

namespace OMA.S_mo_479462

universe u

theorem main :
    ∀ p : ℕ, p.Prime → p % 4 = 3 →
      ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
        (∃ x : K, x ^ 2 = -(p : K)) →
          ¬ p ∣ NumberField.classNumber K := by
  sorry

end OMA.S_mo_479462
