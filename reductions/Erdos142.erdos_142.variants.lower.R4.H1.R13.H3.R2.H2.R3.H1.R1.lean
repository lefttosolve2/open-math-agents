import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
import Mathlib

/-!
# Step `Erdos142…H2.R3.H1.R1`: split off the trivial constant range `C ≤ 1`

`H1` of that reduction is an eventual comparison between two smoothed main terms:

    ∀ C δ : ℝ, 0 < C → 0 < δ → ∀ᶠ p : ℕ in atTop,
      C * (p : ℝ) / log (p : ℝ) ^ (1 + δ) ≤ (p : ℝ) / log (p : ℝ) ^ (1 + δ / 2)

Dividing both sides by the common factor `p / log p ^ (1 + δ)`, the inequality is equivalent to
`C ≤ log (p) ^ (δ / 2)`. The split is on that reduction, by `C ≤ 1` versus `1 < C`:

* `H1` — `C ≤ 1`: since `log p ≥ 1` eventually, `log (p) ^ (δ/2) ≥ 1 ≥ C` for all sufficiently large `p`, so the inequality
  holds **immediately** from the growth of `log` past 1. No asymptotic analysis of the exponent is needed; the case is
  settled by the eventual monotonicity of `log`.
* `H2` — `1 < C`: now the claim is that `log (p) ^ (δ/2)` eventually exceeds the fixed constant `C > 1`, i.e. that
  `log p → ∞` together with `δ > 0` does the work. This is the branch that actually uses the divergence of `log`, and it is
  where the `δ`-dependence matters: larger `δ` reaches any `C` sooner.

The split separates the case where the `δ`-power is irrelevant (because the bound `C` is already dominated by `1`) from the
case where the power must overcome an arbitrary constant. That is the natural division of the statement's content, and it
is the `C`-axis rather than the `δ`-axis because the `δ`-dependence is monotone throughout.

Both branches are nonempty (`C = 1` and `C = 2`), so no empty branch; the `C ≤ 1` branch is *not* an identity but a genuine
consequence of `log p ≥ 1` eventually, so it carries content (round 638's guard applies and is satisfied).

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos142_…_H2_R3` and its `main` concludes a named
reduction namespace; its `open Filter` is repeated below (round 621 — `atTop` is used unqualified); both branches nonempty
(round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

The statement is copied **verbatim** (rounds 668–669): note `Real.log (p : ℝ) ^ (1 + δ)` versus
`Real.log (p : ℝ) ^ (1 + δ / 2)` — the exponents differ between the two sides, which is the whole content.

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R3.H1.R1 of step
-- Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3_H1_R1

open Filter

/-- The range `C ≤ 1`, settled by `log p ≥ 1` eventually. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < C → 0 < δ → C ≤ 1 → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ / 2)

/-- The range `1 < C`, where the divergence of `log` is used. -/
def H2 : Prop :=
  ∀ C δ : ℝ, 0 < C → 0 < δ → 1 < C → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ / 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H1 := by
  intro h1 h2 C δ hC hδ
  by_cases h : C ≤ 1
  · exact h1 C δ hC hδ h
  · exact h2 C δ hC hδ (not_le.mp h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3_H1_R1
