import OMAReductions.R_oeis_a275815_R1
import Mathlib

/-!
# Step `oeis-a275815.R1.H2.R1`: split off the least admissible `n = 6`

`H2` of that reduction makes `8*(n-2)^2` an upper bound for every achievable move count:

    ∀ n : ℕ, 6 ≤ n → ∀ m ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}, m ≤ 8*(n-2)^2

The hypothesis `6 ≤ n` is a legible **non-strict** lower bound, so its least element is **`6`**. The split is by `n = 6` versus `n ≠ 6`.

**The bound half of a pair whose membership half was reduced at round 962**, completing the parent and continuing the constructive use of the per-parent rule (round 968). Both
hypotheses carry `6 ≤ n`, so per round 874's shared-bound rule the axis transfers without recomputation:

| | `H1` (round 962) | **`H2` (this round)** |
|---|---|---|
| statement | `8*(n-2)^2` ∈ the set | `∀ m` in the set, `m ≤ 8*(n-2)^2` |
| shared bound | `6 ≤ n` | `6 ≤ n` |
| split | `n = 6` | `n = 6` |

**Together they say the bound is attained** — `H1` gives membership, `H2` gives the upper bound, so `8*(n-2)^2` is the *maximum* achievable move count. That is the fifth
membership/bound pair in the lane and the clearest instance: the two halves compose into a maximality claim neither states alone.

**`m` is bound by the membership quantifier** (`∀ m ∈ {…}`), so it supplies no axis (rounds 839–843). The set-builder binds `m` again internally, and the `∃ s` binds `s`. Three
binders, `n` alone free (rounds 943/955/958/959).

**`8*(n-2)^2`** — the same expression as round 962's, reproduced with the parent's spacing: no spaces around `*`, and the subtraction parenthesised inside the square. At `n = 6` it
is `8 · 16 = 128`.

**The comparison `m ≤ 8*(n-2)^2`** has the bound on the right, matching the parent's direction. A flipped `≤` would state a lower bound instead and compile.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a275815_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a275815.R1.H2.R1 of step oeis-a275815.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a275815_R1_H2_R1

open OMA.S_oeis_a275815

/-- The least admissible `n = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n = 6 →
    ∀ m ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}, m ≤ 8*(n-2)^2

/-- The remaining range `n ≠ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 6 →
    ∀ m ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}, m ≤ 8*(n-2)^2

theorem main : H1 → H2 → OMA.R_oeis_a275815_R1.H2 := by
  intro h1 h2 n h6
  by_cases h : n = 6
  · exact h1 n h6 h
  · exact h2 n h6 h

end OMA.R_oeis_a275815_R1_H2_R1
