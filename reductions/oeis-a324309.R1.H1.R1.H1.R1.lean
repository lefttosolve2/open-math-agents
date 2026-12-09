import OMAReductions.R_oeis_a324309_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a324309.R1.H1.R1.H1.R1`: halve the finite interval `(126, 200]`

`H1` of that reduction is the finite verification preceding the main statement: for every `n` in `(126, 200]`,
`2^n` has the doubling property.

    ∀ n, 126 < n → n ≤ 200 → HasDouble (2^n)

The range is finite (74 values), so halving it at `n = 163` splits one computation into two:

* `H1` — `n ≤ 163` (37 values, `127 … 163`);
* `H2` — `163 < n` (37 values, `164 … 200`).

Both halves are nonempty, disjoint and exhausting, so no value is lost or counted twice. Note the sibling step of
this same reduction (`H2`) was already split by parity of `n` in an earlier round, so this file now carries two
orthogonal reductions of its two hypotheses. `main` is `by_cases` on `n ≤ 163`.
-/

-- Reduction oeis-a324309.R1.H1.R1.H1.R1 of step oeis-a324309.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a324309_R1_H1_R1_H1_R1

open OMA.S_oeis_a324309

/-- The lower half `127 … 163`. -/
def H1 : Prop :=
  ∀ n : ℕ, 126 < n → n ≤ 163 → HasDouble (2 ^ n)

/-- The upper half `164 … 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 163 < n → n ≤ 200 → HasDouble (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a324309_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 163
  · exact h1 n hlo h
  · exact h2 n (by omega) hhi

end OMA.R_oeis_a324309_R1_H1_R1_H1_R1
