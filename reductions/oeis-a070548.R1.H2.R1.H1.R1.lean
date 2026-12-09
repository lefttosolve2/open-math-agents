import OMAReductions.R_oeis_a070548_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a070548.R1.H2.R1.H1.R1`: split at the critical exponent `ε = 1/2`

`H1` of that reduction is the RH-conditional error bound

    RiemannHypothesis →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, |countSign 1 n − countSign (−1) n| < n^(1/2 + ε)

The split is at `ε = 1/2`, which is **the critical exponent**, not an arbitrary cut:

* `H1` — `1/2 ≤ ε`, i.e. exponent `1/2 + ε ≥ 1`. Here the right-hand side grows at least linearly, while the
  left-hand side is a difference of two counts each bounded by `n`, so the inequality is expected to hold for
  *structural* reasons and should not need RH at all. This is the range in which the statement is weak.
* `H2` — `ε < 1/2`, i.e. exponent strictly below `1`. This is the **sharp range**: the bound then says the signed
  bias between the two counts is smaller than any power of `n` above `1/2`, which is exactly the content the
  Riemann Hypothesis supplies (zeros off the critical line would produce oscillations of order `n^(1/2+δ)`).
  This is where RH is genuinely used.

The two halves are nonempty, disjoint and exhaustive, and the division is the classical one: `1/2` is the exponent
at which the statement stops being trivial and starts to be equivalent-in-spirit to RH. `main` supplies the case by
`by_cases`.
-/

-- Reduction oeis-a070548.R1.H2.R1.H1.R1 of step oeis-a070548.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a070548_R1_H2_R1_H1_R1

open OMA.S_oeis_a070548

/-- The weak range `ε ≥ 1/2`, exponent at least `1`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε → 1 / 2 ≤ ε → ∃ N : ℕ, ∀ n ≥ N,
    |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)

/-- The sharp range `ε < 1/2`, where RH does the work. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ N : ℕ, ∀ n ≥ N,
    |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)

theorem main : H1 → H2 → OMA.R_oeis_a070548_R1_H2_R1.H1 := by
  intro h1 h2 hRH ε hε
  by_cases h : 1 / 2 ≤ ε
  · exact h1 hRH ε hε h
  · exact h2 hRH ε hε (by linarith)

end OMA.R_oeis_a070548_R1_H2_R1_H1_R1
