import OMAReductions.R_oeis_a319012_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a319012.R1.H2.R1.H2.R1`: split odd `n` by residue mod 4

`H2` of that reduction: for every **odd** `n > 16`, the value `a n` is not a perfect square:

    ∀ n, Odd n → 16 < n → ¬ IsSquare (a n)

An odd number is `1` or `3` mod `4`, and the two classes constrain the possible square values very differently —
a square is `0` or `1` mod `4`, never `3`. So splitting odd `n` by its residue mod 4 is a genuine arithmetic
dichotomy, not a bookkeeping device:

* `H1` — `n ≡ 1 (mod 4)`;
* `H2` — `n ≡ 3 (mod 4)`.

Both classes are inhabited above the threshold (`n = 17` and `n = 19`) and they exhaust the odd numbers, so
nothing is lost. In the `n ≡ 3` branch the modular obstruction is available directly (a square cannot be `3` mod
`4`), whereas in the `n ≡ 1` branch that route is closed and the argument must go via the size of `a n`.
`main` supplies the case by `by_cases` on `n % 4 = 1`.
-/

-- Reduction oeis-a319012.R1.H2.R1.H2.R1 of step oeis-a319012.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a319012_R1_H2_R1_H2_R1

open OMA.S_oeis_a319012

/-- The class `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 16 < n → n % 4 = 1 → ¬ IsSquare (a n)

/-- The class `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 16 < n → n % 4 ≠ 1 → ¬ IsSquare (a n)

theorem main : H1 → H2 → OMA.R_oeis_a319012_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hgt
  by_cases h : n % 4 = 1
  · exact h1 n hodd hgt h
  · exact h2 n hodd hgt h

end OMA.R_oeis_a319012_R1_H2_R1_H2_R1
