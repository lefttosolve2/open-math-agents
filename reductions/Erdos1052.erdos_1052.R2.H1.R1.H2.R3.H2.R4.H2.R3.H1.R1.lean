import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3
import Mathlib

/-!
# Step `Erdos1052…H2.R4.H2.R3.H1.R1`: split the finite factor-count range at four

`H1` of that reduction classifies the unitary perfect numbers with at most four prime factors:

    ∀ n, IsUnitaryPerfect n → n.primeFactors.card ≤ 4 → n = 6 ∨ n = 60 ∨ n = 90

The hypothesis bounds `card` to the finite range `{0, 1, 2, 3, 4}`, so the split is by `card = 4` versus `card < 4`:

* `H1` — `card = 4`: unitary perfect numbers with exactly four distinct prime factors. The three listed solutions
  (`6 = 2·3`, `60 = 2²·3·5`, `90 = 2·3²·5`) have 2, 3 and 3 factors respectively, so this branch is the **empty-of-solutions
  case at its maximum**: the claim is that nothing with four factors occurs, which is a statement about the boundary of the
  range rather than about any exhibited number.
* `H2` — `card < 4`, i.e. `card ∈ {0,1,2,3}`: the range containing all three solutions, where the classification is
  actually witnessed.

The split is at the top of a **finite** range rather than at its bottom, which makes it the mirror of the more common
boundary peel: `H1` isolates the one count for which the answer is "none", `H2` the counts for which it is "one of these".
Both are nonempty as branches (`card = 4` is achievable in general, and `card ≤ 3` contains `6`), so neither is an empty
case in the round-506 sense.

**Rules checked before writing:** the parent declares `namespace OMA.R_Erdos1052_…_H2_R4_H2_R3` and its `main` concludes
`OMA.R_Erdos1052_…_H2_R4.H2`; no `open` line is needed for the names used; both branches nonempty (round 506/620); the
axis is decidable and involves no existential witness (round 509).

Per round 651–652's policy, addressability is left to `oma.sh check` rather than predicted.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H2.R3.H1.R1 of step
-- Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H2.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3_H1_R1

/-- The maximal count `card = 4`, where the classification admits no solution. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 4 → n.primeFactors.card = 4 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- The range containing the solutions, `card < 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 4 → n.primeFactors.card ≠ 4 →
    n = 6 ∨ n = 60 ∨ n = 90

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3.H1 := by
  intro h1 h2 n hup hle
  by_cases h : n.primeFactors.card = 4
  · exact h1 n hup hle h
  · exact h2 n hup hle h

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3_H1_R1
