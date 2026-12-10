import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
# Step `Erdos1052…H3.R1.H2.R1`: split on the size of the 2-adic valuation

`H2` of that reduction bounds the count of odd prime factors by the 2-adic valuation plus one:

    ∀ n, IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

The split is on whether `v₂(n) ≤ 1` or `v₂(n) ≥ 2`:

* `H1` — `v₂(n) ≤ 1`: the bound reads `card ≤ 1` or `card ≤ 2`, so `n` has very few odd prime factors. This is the
  regime of the small unitary perfect numbers — `6 = 2·3` has `v₂ = 1` and one odd factor, `60 = 2²·3·5` sits just
  across the boundary.
* `H2` — `v₂(n) ≥ 2`: the bound grows with the valuation, and the statement says the number of odd prime factors is
  controlled by how divisible `n` is by `4`. This is the regime where the additive `+1` is genuinely a slack term rather
  than the binding constraint.

Both regimes are inhabited by known unitary perfect numbers (`6` with `v₂ = 1`, `60` with `v₂ = 2`), so neither branch is
empty, and the two require different arguments: in the first the bound is a small absolute constant, in the second it
moves with `n`.

**Rules checked before writing:** the parent declares `namespace OMA.R_Erdos1052_…_H3_R1` and its `main` concludes
`OMA.R_Erdos1052_…_H3_R1.H3` (verified above); no `open` line needed for the names in this statement; both branches
inhabited (round 506/620); the axis is decidable and involves no existential witness (round 509).

Per round 651's revised policy, addressability is **tested by `oma.sh check`** rather than predicted from the parent's
shape — the four previous attempts at such a prediction were all wrong.
-/

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R1.H2.R1 of step
-- Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1_H2_R1

/-- The small-valuation regime `v₂(n) ≤ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ 1 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- The large-valuation regime `2 ≤ v₂(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 2 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hup
  by_cases h : n.factorization 2 ≤ 1
  · exact h1 n hup h
  · exact h2 n hup (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1_H2_R1
