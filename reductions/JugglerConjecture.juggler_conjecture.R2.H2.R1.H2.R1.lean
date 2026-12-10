import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib

/-!
# Step `Juggler…R2.H2.R1.H2.R1`: split off the boundary iteration count `k = 3`

`H2` of that reduction says the juggler map never returns to its starting point, starting from an odd `n > 1`, for any
iteration count `k ≥ 3`:

    ∀ n k, 1 < n → Odd n → 3 ≤ k → jugglerStep^[k] n ≠ n

The hypothesis `3 ≤ k` makes `k = 3` the smallest admissible count, so the split is by `k = 3` versus `3 < k`:

* `H1` — `k = 3`: `jugglerStep^[3] n ≠ n`, i.e. no odd `n > 1` lies on a **3-cycle**. This is a statement about a specific
  period, comparable to the `k = 2` case handled in round 659 but concerning a longer cycle.
* `H2` — `3 < k`: every longer return time, where the claim must hold for arbitrary `k` — the range in which the
  iteration count is genuinely unbounded rather than a named cycle length.

`k = 3` is the boundary of the admissible set for this statement, and it is the last *named* case: rounds 659 and 660
together cover `k = 1`, `k = 2` (round 659) and `k = 3`, `k > 3` (here), so the two reductions decompose the return-time
question at every small period explicitly and leave the unbounded range as its own obligation.

Both branches are nonempty (`k = 3` and `k = 4`), so there is no empty branch; the axis is decidable and involves no
witness.

**Rules checked before writing:** parent declares `namespace OMA.R_JugglerConjecture_…_R2_H2_R1` and its `main` concludes
`OMA.R_JugglerConjecture_…_R2.H2`; its `open JugglerConjecture` is repeated below (round 621); both branches nonempty
(round 506/620); the axis is decidable, no witness (round 509); no existential constant (round 582/594); no `let`
(round 486); addressability left to `oma.sh check` per rounds 651–652.
-/

-- Reduction JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R1 of step
-- JugglerConjecture.juggler_conjecture.R2.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1

open JugglerConjecture

/-- The three-step case: no odd `n > 1` lies on a 3-cycle. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → k = 3 → jugglerStep^[k] n ≠ n

/-- The unbounded range `3 < k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → k ≠ 3 → jugglerStep^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n k hn hodd hk
  by_cases h : k = 3
  · exact h1 n k hn hodd hk h
  · exact h2 n k hn hodd hk h

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1
