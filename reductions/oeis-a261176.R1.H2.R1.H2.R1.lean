import OMAReductions.R_oeis_a261176_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a261176.R1.H2.R1.H2.R1`: halve the finite range of board sizes

`H2` of that reduction claims, for board sizes `7 ≤ n ≤ 23` with `n ≠ 11`, the existence of an injective labelling
`f : Fin n × Fin n → ℕ` into `[1, n²]` whose cost is at most `data.getD (n-1) 0`:

    ∀ n, 7 ≤ n → n ≤ 23 → n ≠ 11 → ∃ f, Injective f ∧ (∀ p, 1 ≤ f p ∧ f p ≤ n²) ∧ cost n f ≤ …

The conclusion is an **existential whose body is a conjunction**. That must *not* be split into separate
existentials — `(∃f, A f)` and `(∃f, B f)` may use different witnesses, so conjoining them proves nothing
(round-509). Instead the split halves the **finite range of `n`**, which is the safe axis here:

* `H1` — the lower half `7 ≤ n ≤ 15`;
* `H2` — the upper half `16 ≤ n ≤ 23`.

Both halves are nonempty and together cover the range; `n ≠ 11` is passed to whichever applies. Each half is a
smaller finite search, so a proof (in practice an explicit labelling per size) can be supplied independently per
half. `main` is `by_cases` on `n ≤ 15`.
-/

-- Reduction oeis-a261176.R1.H2.R1.H2.R1 of step oeis-a261176.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a261176_R1_H2_R1_H2_R1

open OMA.S_oeis_a261176

/-- The lower half of the size range. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 15 → n ≠ 11 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0

/-- The upper half of the size range. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 23 → n ≠ 11 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0

theorem main : H1 → H2 → OMA.R_oeis_a261176_R1_H2_R1.H2 := by
  intro h1 h2 n h7 h23 h11
  by_cases h : n ≤ 15
  · exact h1 n h7 h h11
  · exact h2 n (by omega) h23 h11

end OMA.R_oeis_a261176_R1_H2_R1_H2_R1
