import Mathlib

/-!
# A090496: Bacher's arithmetic-progression conjecture for Bernoulli numerators

Source: https://oeis.org/A090496
Credit: @Maticfu

For `n ≥ 1` let `u n` be the numerator of `B₂ₙ / (2n)` (A001067) and `v n` the numerator of
`B₂ₙ / (2n(2n − 1))` (A046968); A090496 lists the quotients `u n / v n` for those `n` where they
differ from `1` (there it is also described as `gcd(A001067(n), 2n − 1)`), starting

  `37, 103, 37, 59, 131, 37, 67, 37, 283, 59, 37, 101, 691, 37, 67, 37, 59, 157, 37, 617, ...`.

Roland Bacher conjectures that the `n` with a given quotient `p` form an arithmetic progression
`n₀ + d·k` with `d = p(p − 1)/2`; e.g. the quotients `37` occur exactly at `n = 574 + 666·k`
(`666 = 37·36/2`) and the quotient `59` at `n = 1269 + 1711·k` (`1711 = 59·58/2`). `main` states
the conjecture: for every prime `p` which occurs, the set of such `n` is one full residue class
modulo `p(p − 1)/2`.

The rendering was checked against the entry: the quotient computed from these definitions is `1` for
all `1 ≤ n ≤ 573`, is `37` at `n = 574` and is `59` at `n = 1269` and `n = 2980`, so the first
cases of the progression `574 + 666·k` and `1269 + 1711·k` are reproduced exactly.
-/

namespace OMA.S_oeis_a090496

open Rat

/-- Numerator of `B₂ₙ / (2n)` (A001067). -/
noncomputable def u (n : ℕ) : ℤ := ((bernoulli (2 * n) : ℚ) / (2 * n)).num

/-- Numerator of `B₂ₙ / (2n(2n − 1))` (A046968). -/
noncomputable def v (n : ℕ) : ℤ := ((bernoulli (2 * n) : ℚ) / (2 * n * (2 * n - 1))).num

/-- The quotient `u n / v n` whose values are A090496 (it is `1` when the numerators agree). -/
noncomputable def q (n : ℕ) : ℤ := u n / v n

/-- A090496, as conjectured by Roland Bacher: for a prime `p` that occurs as a quotient, the `n`
with `q n = p` are exactly the terms of an arithmetic progression with difference `p(p − 1)/2`. -/
theorem main : ∀ p : ℕ, p.Prime → (∃ n : ℕ, 1 ≤ n ∧ q n = (p : ℤ)) →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, 1 ≤ n →
      (q n = (p : ℤ) ↔ ∃ k : ℕ, n = n₀ + k * (p * (p - 1) / 2)) := by
  sorry

end OMA.S_oeis_a090496
