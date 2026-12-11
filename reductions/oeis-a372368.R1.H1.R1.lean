import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H1.R1`: split off the initial index `n = 1`

`H1` of that reduction is a positivity statement for the sequence:

    ∀ n : ℕ, 1 ≤ n → 1 ≤ a n

The split is by `n = 1` versus `n ≥ 2`:

* `H1` — `n = 1`: the claim becomes `1 ≤ a 1`, a statement about the **initial value** of the sequence. It is the
  seed from which the rest of the sequence is generated, so it is the one index whose value cannot be inferred
  from earlier terms.
* `H2` — `n ≥ 2`: the claim concerns a term reachable by the recurrence, and can in principle be established from
  the earlier terms together with the defining relation of `a`.

The two branches are exhaustive and decidable, and they differ in kind: one is a base value, the other a
propagation step. Isolating the base value is what allows the propagation argument in `H2` to assume positivity of
its predecessors rather than re-deriving it from scratch. `main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a372368.R1.H1.R1 of step oeis-a372368.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a372368_R1_H1_R1

open OMA.S_oeis_a372368

/-- The initial value. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → 1 ≤ a n

/-- The propagated values `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → 1 ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a372368_R1_H1_R1
