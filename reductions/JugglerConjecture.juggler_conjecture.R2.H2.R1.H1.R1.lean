import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib

/-!
# Step `Juggler…R2.H2.R1.H1.R1`: split the two admissible iteration counts

`H1` of that reduction says that the juggler map has no fixed point reached in one or two steps, starting from an odd
`n > 1`:

    ∀ n k, 1 < n → Odd n → 0 < k → k ≤ 2 → jugglerStep^[k] n ≠ n

The hypotheses `0 < k` and `k ≤ 2` confine `k` to the **two-element set `{1, 2}`**, so the split is into those two cases:

* `H1` — `k = 1`: `jugglerStep n ≠ n`, i.e. no odd `n > 1` is a fixed point of the juggler map. This is a statement about
  a single application of the map.
* `H2` — `k = 2`: `jugglerStep^[2] n ≠ n`, i.e. no odd `n > 1` returns to itself after two steps (no 2-cycle through
  `n`). This concerns the second iterate and is not implied by the first: a two-step return is compatible with the map
  having no fixed point.

Splitting a **finite small range** this way gives two complete sub-cases rather than "the smallest value versus
everything else" (the distinction established at round 615), and each branch is a genuinely different dynamical claim
(fixed point versus cycle of length two). Both branches are nonempty since `k = 1` and `k = 2` both satisfy `0 < k ≤ 2`.

**Rules checked before writing:** parent declares `namespace OMA.R_JugglerConjecture_…_R2_H2_R1` and its `main` concludes
`OMA.R_JugglerConjecture_…_R2.H2`; its `open JugglerConjecture` is repeated below (round 621 — the statement uses
`jugglerStep` unqualified); both branches nonempty (round 506/620); the axis is decidable and involves no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).
-/

-- Reduction JugglerConjecture.juggler_conjecture.R2.H2.R1.H1.R1 of step
-- JugglerConjecture.juggler_conjecture.R2.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H1_R1

open JugglerConjecture

/-- The one-step case: no odd `n > 1` is a fixed point. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 0 < k → k ≤ 2 → k = 1 → jugglerStep^[k] n ≠ n

/-- The two-step case: no odd `n > 1` returns after two steps. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 0 < k → k ≤ 2 → k ≠ 1 → jugglerStep^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 n k hn hodd hk0 hk2
  by_cases h : k = 1
  · exact h1 n k hn hodd hk0 hk2 h
  · exact h2 n k hn hodd hk0 hk2 h

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H1_R1
