import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2
import Mathlib

/-!
# Step `Oppermann…parts.ii.R1.H2.R2.H3.R1`: split off the boundary value `x = 1001`

`H3` of that reduction is the unconditional upper bound for the non-prime part of the von Mangoldt second moment:

    ∀ x, 1000 < x →
      ∑_{n ∈ Ioo (x²) (x(x+1)), ¬ n.Prime} (vonMangoldt n)²  ≤  (log(x(x+1)))² / 2

This is the **companion** to the family's `H2`: where `H2` asserts a *strict* lower bound conditioned on a non-prime
prime power existing in the interval, `H3` asserts the unconditional upper bound without any existence hypothesis.
Together they sandwich the non-prime von Mangoldt moment.

The split is by `x = 1001` versus `1001 < x`, since `1000 < x` makes `1001` the smallest admissible value:

* `H1` — `x = 1001`: the sum ranges over a **fixed** finite interval, so both sides are concrete numbers and the
  inequality is a single computation.
* `H2` — `1001 < x`: the general case, where the bound must hold for arbitrary `x` above the threshold — the range in
  which the comparison to `(log x²)²/2` is genuinely asymptotic.

Both branches are nonempty (`x = 1001` and `x = 1002`), so no empty branch. The conclusion is a single inequality, so
the glue is a plain `by_cases`.

**Rules checked before writing:** parent declares `namespace OMA.R_Oppermann_…_R1_H2_R2` (round 619); its
`open Finset ArithmeticFunction` is repeated below (round 621); both branches inhabited (round 506/620).

This is the third and last splittable hypothesis of the family opened deliberately at round 631 — the run in it is
631 (57 s, cold), 632 (18 s), 633 (expected ~18 s), amortising the opening cost across three rounds as intended.
-/

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H3.R1 of step
-- Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H3
-- Credit: @thread3d

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H3_R1

open Finset ArithmeticFunction

/-- The boundary value `x = 1001`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x → x = 1001 →
    (∑ n ∈ (Ioo (x ^ 2) (x * (x + 1))).filter (fun n => ¬ n.Prime), (vonMangoldt n) ^ 2) ≤
      (Real.log ((x * (x + 1) : ℕ) : ℝ)) ^ 2 / 2

/-- The general case `1001 < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → x ≠ 1001 →
    (∑ n ∈ (Ioo (x ^ 2) (x * (x + 1))).filter (fun n => ¬ n.Prime), (vonMangoldt n) ^ 2) ≤
      (Real.log ((x * (x + 1) : ℕ) : ℝ)) ^ 2 / 2

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2.H3 := by
  intro h1 h2 x hx
  by_cases h : x = 1001
  · exact h1 x hx h
  · exact h2 x hx h

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H3_R1
