import Mathlib

/-!
# OEIS A235063: Continued fraction expansion of `∑_{i ≥ 0} 1 / 2^(2^i + 1)`

Source: https://oeis.org/A235063

A235063 gives the simple continued fraction partial quotients of
`α = ∑_{i ≥ 0} 1 / 2^(2^i + 1) = 0.40821075451094657... = (1/2) * A007400`:
`α = [0; 2, 2, 4, 2, 8, 3, 8, 1, 8, 3, 4, 2, 12, 2, 8, 1, ...]`.

Conjecture (Ralf Stephan, Jan 03 2014): The partial quotients `a(n)` (`n ≥ 1`, starting
`a(1) = 2, a(2) = 2, a(3) = 4`, matching the PARI program
`a(n) = contfrac(suminf(i=0, 1/2^(2^i+1)))[n+1]`) satisfy the recurrence:
* `a(8n) = 1` (`n ≥ 1`),
* `a(8n + 4) = a(16n + 14) = a(32n + 26) = 2`,
* `a(16n + 6) = a(32n + 10) = 3`,
* `a(8n + 3) = 4`,
* `a(8n + 7) = a(16n + 5) = a(32n + 9) = 8`,
* `a(16n + 13) = a(32n + 25) = 12`,
* `a(8n + 1) = a(4n + 1)` and `a(8n + 2) = a(4n + 2)`.

Formalization notes:
* `alpha` is `∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)`.
* `a n` extracts the `n`-th partial quotient from Mathlib's simple continued fraction stream
  `GenContFract.IntFractPair.stream alpha n` (so `a 0 = ⌊alpha⌋ = 0`, and for `n ≥ 1`,
  `a n` is the `n`-th partial denominator of `GenContFract.of alpha`).
-/

namespace OMA.S_oeis_a235063

/-- The constant `α = ∑_{i ≥ 0} 1 / 2^(2^i + 1)`. -/
noncomputable def alpha : ℝ :=
  ∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)

/-- The `n`-th partial quotient of the simple continued fraction of `alpha`
(`a 0 = 0`, `a 1 = 2`, `a 2 = 2`, `a 3 = 4`, ...). -/
noncomputable def a (n : ℕ) : ℕ :=
  match GenContFract.IntFractPair.stream alpha n with
  | some p => p.b.toNat
  | none => 0

/-- Conjectured recurrence for OEIS A235063. -/
theorem main :
    a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 4 ∧
    (∀ n : ℕ, 1 ≤ n → a (8 * n) = 1) ∧
    (∀ n : ℕ, a (8 * n + 4) = 2 ∧ a (16 * n + 14) = 2 ∧ a (32 * n + 26) = 2) ∧
    (∀ n : ℕ, a (16 * n + 6) = 3 ∧ a (32 * n + 10) = 3) ∧
    (∀ n : ℕ, a (8 * n + 3) = 4) ∧
    (∀ n : ℕ, a (8 * n + 7) = 8 ∧ a (16 * n + 5) = 8 ∧ a (32 * n + 9) = 8) ∧
    (∀ n : ℕ, a (16 * n + 13) = 12 ∧ a (32 * n + 25) = 12) ∧
    (∀ n : ℕ, a (8 * n + 1) = a (4 * n + 1) ∧ a (8 * n + 2) = a (4 * n + 2)) := by
  sorry

end OMA.S_oeis_a235063
