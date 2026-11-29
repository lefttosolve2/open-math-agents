import Mathlib

/-!
# A078719: number of odd terms in the Collatz trajectory down to 1

Source: https://oeis.org/A078719
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the number of odd terms among
`n, f(n), f(f(n)), ..., 1` for the Collatz function (until reaching `1`
for the first time), or `-1` if the trajectory never reaches `1`.

Conjecture (verbatim in the entry): "A famous conjecture states that
n, f(n), f(f(n)),.... eventually reaches 1." (the Collatz conjecture).
`main` states that conjecture; without it `a(n) = -1` could occur.

## Encoding

* `f n = n / 2` for even `n`, `3 n + 1` for odd `n`.
* `main`: every `n ≥ 1` reaches `1` after finitely many iterations.
  `n ≥ 1` only: `f 0 = 0` is a fixed point.
-/

namespace OMA.S_oeis_a078719

/-- The Collatz map: `n / 2` if `n` is even, `3 n + 1` if `n` is odd. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture cited in A078719: every `n ≥ 1` reaches
`1` under `f`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, Nat.iterate f t n = 1 := by
  sorry

end OMA.S_oeis_a078719
