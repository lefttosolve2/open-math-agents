import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a367711…H2.R2.H1.R1.H2.R1`: split off the degenerate value `a n = 1`

`H2` of that reduction: for every `n ≥ 8`, the sum of prime factors of `a n` is strictly below `n`:

    ∀ n, 8 ≤ n → sopfr (a n) < n

The split is by whether **`a n` is `1`**, which is the degenerate value for a sum-of-prime-factors function:
`sopfr 1 = 0` by the standard convention (an empty sum over the prime factorisation), so the inequality holds with
no information about `n` at all beyond `n ≥ 8 > 0`.

* `H1` — `a n = 1`: the conclusion reduces to `0 < n`, immediate from `8 ≤ n`;
* `H2` — `a n ≠ 1`: the substantive case, where `a n` has at least one prime factor and the bound `sopfr (a n) < n`
  must actually be established from the size and factor structure of `a n`.

The case is exhaustive and decidable, and the two branches differ exactly in whether any prime factor exists — so
isolating the degenerate value states `H2`'s content in the form where the `sopfr` is genuinely being bounded.
`main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a367711.R1.H2.R2.H1.R1.H2.R1 of step oeis-a367711.R1.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a367711

/-- The degenerate value `a n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → a n = 1 → sopfr (a n) < n

/-- The case `a n ≠ 1`, where `a n` has a prime factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → a n ≠ 1 → sopfr (a n) < n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : a n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1
