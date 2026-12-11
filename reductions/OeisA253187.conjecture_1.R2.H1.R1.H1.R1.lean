import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1
import Mathlib

/-!
# Step `OeisA253187…H1.R1.H1.R1`: split off the least admissible `d = 79`

`H1` of that reduction is the **prime** companion of its sibling `H2` (reduced at round 796):

    ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
      d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
      ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

The only difference from `H2` is the sign of the primality hypothesis — `Nat.Prime d` here versus `¬ Nat.Prime d` there — which **reverses the
admissible set**. Candidates ≡ 7 (mod 24) are `7, 31, 55, 79, 103, …`:

| candidate | prime? | in exclusion set? | admissible |
|---|---|---|---|
| 7 | ✓ | ✗ **in set** | no |
| 31 | ✓ | ✗ **in set** | no |
| 55 (= 5·11) | ✗ | — | no |
| **79** | ✓ | ✓ not in set | **yes** |

So the least admissible value is **`79`**, and the split is `d = 79` versus `d ≠ 79`.

**The two siblings partition the residue class.** `H1` takes the primes, `H2` takes the composites — so the pair covers every squarefree
`d ≡ 7 (mod 24)` not in the exclusion set. Their least elements are far apart (`79` and `55`) precisely because the primality condition
splits the same candidate sequence into interleaved halves:

| | candidates ≡ 7 (mod 24) | least admissible |
|---|---|---|
| `H1` (prime) | 7, 31, **79**, 103, … | **79** |
| `H2` (composite) | **55**, 871, … | **55** |

This is the alternating-parity pattern of rounds 684–689, but driven by **primality** rather than parity — the second instance of a
complementary pair whose boundaries interleave within one residue class (round 773 was the first for a prime-scan boundary).

**A redundant-looking but load-bearing exclusion.** For this sibling the exclusion set is *not* redundant with primality: `7` and `31` are
prime, and it is precisely the Finset that removes them. So the same Finset that overlapped the primality filter in `H2` (round 796) is doing
**independent** work here — the redundancy is branch-specific, the round-760/764/790 pattern appearing in a new place.

**Round 727–729:** the conclusion's `∃ a b c` over a conjoined body is left intact (round 509's trap if split); the split is on a
hypothesis-side parameter.

Both branches are nonempty (`d = 79` and `d = 103`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1` with **no `open` line** (verified by
grep, round 621). The eight-element Finset carries an explicit `: Finset ℕ`, reproduced. **Addressability needed no test**: round 796
established this parent is addressable via its `H2`, and round 748's per-parent rule classifies `H1` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the only token
differing from round 796's statement is `Nat.Prime d` versus `¬ Nat.Prime d`, and that difference was reproduced exactly.
-/

-- Reduction OeisA253187.conjecture_1.R2.H1.R1.H1.R1 of step OeisA253187.conjecture_1.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H1_R1

/-- The least admissible prime `d = 79`. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    d = 79 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- The remaining admissible primes. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    d ≠ 79 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R1.H1 := by
  intro h1 h2 d hsq hmod hp hnot
  by_cases h : d = 79
  · exact h1 d hsq hmod hp hnot h
  · exact h2 d hsq hmod hp hnot h

end OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H1_R1
