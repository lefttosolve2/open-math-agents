import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Step `oeis-a402155.R1.H1.R1`: split off the symmetric index `m = 0`

`H1` of that reduction is an approximate-symmetry statement for the counting function `c`:

    ∀ N : ℕ, ∀ m : ℤ, |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1

The split is by `m = 0`, which is the unique index fixed by the reflection `m ↦ -m`:

* `H1` — `m = 0`. Both arguments of `c` coincide (`-0 = 0`), so the difference is `0` and the bound is
  immediate: `|0| ≤ 1`. This branch needs no information about `c` at all.
* `H2` — `m ≠ 0`. Then `m` and `-m` are **distinct** indices, and the statement has genuine content: it says the
  counts at a reflected pair of indices differ by at most one. This is where any argument about the reflection
  symmetry must live.

The two branches are exhaustive and decidable, and they are genuinely different: the trivial branch exploits
`-0 = 0`, which is exactly what fails for every other `m`. `main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a402155.R1.H1.R1 of step oeis-a402155.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a402155_R1_H1_R1

open OMA.S_oeis_a402155

/-- The fixed index `m = 0`, where the two arguments coincide. -/
def H1 : Prop :=
  ∀ N : ℕ, ∀ m : ℤ, m = 0 → |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1

/-- The case `m ≠ 0`, where `m` and `-m` are distinct. -/
def H2 : Prop :=
  ∀ N : ℕ, ∀ m : ℤ, m ≠ 0 → |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H1 := by
  intro h1 h2 N m
  by_cases h : m = 0
  · exact h1 N m h
  · exact h2 N m h

end OMA.R_oeis_a402155_R1_H1_R1
