import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1
import Mathlib

/-!
# Step `OeisA253187…H1.R1.H2.R1`: split off the least admissible `d = 55`

`H2` of that reduction is a ternary quadratic representation claim:

    ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
      d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
      ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

The **congruence** `d % 24 = 7` is the legible restrictor, and the candidates are `7, 31, 55, 79, 103, …`:

| candidate | `Squarefree` | `¬ Prime` | not excluded | admissible |
|---|---|---|---|---|
| 7 | ✓ | ✗ (prime) | ✗ (in set) | no |
| 31 | ✓ | ✗ (prime) | ✗ (in set) | no |
| **55** (= 5·11) | ✓ | ✓ | ✓ | **yes** |

So the least admissible value is **`55`**, and the split is `d = 55` versus `d ≠ 55`.

**A congruence restrictor is the legible middle case.** The lane has now computed admissible sets from every kind of restrictor:

| restrictor | example round | work required |
|---|---|---|
| explicit enumeration | 795 | none — read off |
| **congruence + primality + exclusion** | **796** | **enumerate the residue class, test three conditions** |
| intersect several inequalities | 759 | intersect |
| scan for a prime | 773 | factor candidates |
| opaque predicate | 686, 752 | none available — range peel |

The congruence fixes the candidate *sequence* (an arithmetic progression, step 24) and the remaining conditions filter it — so the computation is
mechanical rather than open-ended, but not free.

**The exclusion set overlaps the primality filter.** `7` and `31` are excluded *twice* — once by `¬ Prime d` and once by membership in the
Finset. So the enumeration and the primality test are not independent; the Finset records specific values the author wanted excluded
regardless. That redundancy is why the first survivor is `55` rather than something between `31` and `55`: there is no other candidate
≡ 7 (mod 24) in that interval at all.

**Round 727–729:** the conclusion's `∃ a b c` is a single existential over a conjoined body — the round-509 trap if split, so it is left
intact and each branch receives it wholesale. The split is on a hypothesis-side parameter.

**Round 761's check:** `d = 55` does not settle the representation claim, so no tautological branch.

Both branches are nonempty (`d = 55` and `d = 79`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1` with **no `open` line** (verified by
grep, round 621), so `Nat.Prime` and `Squarefree` are used at their accessible names and no extra open is needed. The eight-element Finset
carries an explicit `: Finset ℕ`, reproduced. **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the three conjuncts
`a % 6 = 5`, `b % 6 = 1`, and `2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d` were each reproduced, including the coefficients `2, 2, 3`.
-/

-- Reduction OeisA253187.conjecture_1.R2.H1.R1.H2.R1 of step OeisA253187.conjecture_1.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1

/-- The least admissible value `d = 55`. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    d = 55 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- The remaining admissible values. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    d ≠ 55 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R1.H2 := by
  intro h1 h2 d hsq hmod hnp hnot
  by_cases h : d = 55
  · exact h1 d hsq hmod hnp hnot h
  · exact h2 d hsq hmod hnp hnot h

end OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1
