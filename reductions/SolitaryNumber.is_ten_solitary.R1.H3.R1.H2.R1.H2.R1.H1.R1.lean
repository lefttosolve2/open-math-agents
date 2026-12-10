import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `SolitaryNumber…H2.R1.H2.R1.H1.R1`: split off the least admissible prime-count `0`

`H1` of that reduction is the complement of its sibling `H2` (reduced at round 861):

    ∀ n : ℕ, Odd n → IsSquare n → n.primeFactors.card ≤ 6 → σ 1 n * 10 ≠ 18 * n

Where round 861's `H2` had the **lower** bound `7 ≤ card`, this has the **upper** bound `card ≤ 6`. Per round 857's symmetry rule, an upper-only bound gives
least admissible value **`0`**, so the split is by `n.primeFactors.card = 0` versus `≠ 0`.

| | round 861 (`H2`) | round 862 (`H1`) |
|---|---|---|
| bound | `7 ≤ card` (lower) | `card ≤ 6` (upper) |
| least admissible | `7` | **`0`** |

So the pair partitions the possible prime-counts at `6`/`7`, and the two boundaries are `7` and `0` — far apart, the round-858 phenomenon again: complementary
halves have boundaries at their respective least elements.

**`card = 0` is a substantial case, not an edge case**: `n.primeFactors.card = 0` means `n` has no prime factors, i.e. `n = 1`. Combined with `Odd` and
`IsSquare`, the branch asserts the inequality at `n = 1`, where `σ 1 1 * 10 = 10` and `18 * 1 = 18`, so `10 ≠ 18` — the branch is provable by computation. That
makes it the round-826 kind: the boundary branch is easy for a structural reason (the quantities evaluate) rather than by being first.

**Two hypotheses repeated in both branches** (`Odd n`, `IsSquare n`) plus the respective cardinality condition. The `IsSquare` hypothesis is what makes `n = 1`
the only `card = 0` candidate consistent with `Odd` — though the branch does not need that, since it is provable directly.

**The scoped open is repeated** — `open ArithmeticFunction` and `open scoped ArithmeticFunction.sigma` — required for `σ 1 n` to parse (rounds 621/779/861).

**The numerals `10` and `18` again must not be transposed.**

Both branches are nonempty (`card = 0` and `card = 1`), so no empty branch.

**Rules checked before writing:** parent declares the long namespace with **two** opens; both repeated (round 621). Namespace convention verified by the check
(round 856's lesson). **Addressability needed no test**: round 861 established this parent is addressable via its `H2` (round 748's per-parent rule). No
`let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the four-hypothesis chain.
-/

-- Reduction SolitaryNumber.is_ten_solitary.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step
-- SolitaryNumber.is_ten_solitary.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The least admissible prime-count `0`, i.e. `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → n.primeFactors.card ≤ 6 →
    n.primeFactors.card = 0 → σ 1 n * 10 ≠ 18 * n

/-- The remaining admissible prime-counts `1 … 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → n.primeFactors.card ≤ 6 →
    n.primeFactors.card ≠ 0 → σ 1 n * 10 ≠ 18 * n

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hod hsq h6
  by_cases h : n.primeFactors.card = 0
  · exact h1 n hod hsq h6 h
  · exact h2 n hod hsq h6 h

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H1_R1
