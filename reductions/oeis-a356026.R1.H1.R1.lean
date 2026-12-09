import OMAReductions.R_oeis_a356026_R1
import Mathlib

/-!
# Step `oeis-a356026.R1.H1.R1`: split the two surjectivity claims

`H1` of that reduction is a **conclusion-conjunction**: for every positive integer `m`, both `a` and `b` attain the
value `m`:

    ∀ m, 0 < m → (∃ n, a n = m) ∧ ∃ n, b n = m

The conjunction sits in the conclusion, after the quantifier, so it splits into the two statements

* `H1` — `a` is surjective onto the positive integers;
* `H2` — `b` is surjective onto the positive integers,

each of which is a clean `∀ m, 0 < m → ∃ n, …` claim. They are genuinely independent: the two sequences are
different (the reduction's `H2` separately asserts that `{n | a n < b n}` is infinite, i.e. that they differ
infinitely often), so a proof that `a` hits every value says nothing about `b`, and vice versa. No witness is
shared between them, so unlike the round-509 trap there is no choice for `main` to make — it simply pairs the two
proofs.
-/

-- Reduction oeis-a356026.R1.H1.R1 of step oeis-a356026.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a356026_R1_H1_R1

open OMA.S_oeis_a356026

/-- Surjectivity of `a` onto the positive integers. -/
def H1 : Prop := ∀ m, 0 < m → ∃ n, a n = m

/-- Surjectivity of `b` onto the positive integers. -/
def H2 : Prop := ∀ m, 0 < m → ∃ n, b n = m

theorem main : H1 → H2 → OMA.R_oeis_a356026_R1.H1 := by
  intro h1 h2 m hm
  exact ⟨h1 m hm, h2 m hm⟩

end OMA.R_oeis_a356026_R1_H1_R1
