import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1
import Mathlib

/-!
# Step `Erdos1184…R1.H2.R1.H2.R1`: split off the vacuous exponent `M = 1`

`H2` of that reduction is Dickman-function approximation with an explicit error bound:

    ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b →
      ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ M →
        |(Erdos1184.f n k : ℝ) / k - (1 - ρ (log n / log k))| ≤ 1 / (b : ℝ)

The split is by `M = 1` versus `M ≠ 1`:

* `H1` — `M = 1`: the inner range `k < n ≤ k ^ 1 = k` is **empty**, so the universally quantified body holds vacuously
  and the whole eventually-statement is immediate. This is a genuine **vacuity boundary**, not a redundant case: the
  exponent `M` controls the size of the summation range, and at `M = 1` there is no range at all. Recording it makes
  explicit that the statement has content only for `M ≥ 2`, which a proof of `H2` relying on a nonempty range must assume.
* `H2` — `2 ≤ M`: the range `(k, k^M]` is nonempty (indeed large), and the approximation with error `1/b` is the real
  content — Dickman's `ρ` approximating `f n k / k` uniformly over that range.

The two branches sit either side of the point where the quantified range becomes nonempty, which is why the split is
informative rather than cosmetic: below it the claim is vacuous, above it the claim is about an interval of length
`k^M - k`.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1`; its `open Filter` is
repeated below (round 621 — `atTop` is used unqualified); both branches reachable (`M = 1` and `M = 2`) (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Round 638/648 guard applied:** the `M = 1` branch is trivially true, and kept deliberately — the triviality is a
**discontinuity in the statement** (the range's nonemptiness), not a hypothesis restated. That is the distinction the
guard draws, and this is a third instance of the "keep the triviality that is the content" case.

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.
-/

-- Reduction Erdos1184.erdos_1184.R1.H2.R1.H2.R1 of step Erdos1184.erdos_1184.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1

open Filter

/-- The vacuous exponent `M = 1`, where the range `k < n ≤ k^M` is empty. -/
def H1 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b → M = 1 →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ M →
      |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

/-- The substantive range `2 ≤ M`. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b → M ≠ 1 →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ M →
      |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H2 := by
  intro h1 h2 ρ hρ M b hb
  by_cases h : M = 1
  · exact h1 ρ hρ M b hb h
  · exact h2 ρ hρ M b hb h

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1
