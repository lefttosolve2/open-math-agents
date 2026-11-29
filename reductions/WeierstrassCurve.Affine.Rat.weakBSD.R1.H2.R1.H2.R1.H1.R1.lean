import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1
-- Credit: @KimChi-1226

/-!
# Splitting Kolyvagin + Gross-Zagier Sha finiteness into analytic continuation, rank 0, and rank 1

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1` (finiteness of `Ш(E/ℚ)` whenever
the Hasse-Weil L-series has meromorphic order `0` or `1` at `s = 1`) into three classical,
independent theorems stated in concrete analytic terms without `meromorphicOrderAt`:

* `H1`: Hasse-Weil analytic continuation over `ℚ` (`HasAnalyticContinuation E L`, i.e. modularity).
* `H2`: Kolyvagin's rank-0 Sha-finiteness theorem: whenever an analytic continuation `L` of `E`
  satisfies `L 1 ≠ 0`, the Tate-Shafarevich group `E.tateShafarevich` is finite.
* `H3`: Gross-Zagier + Kolyvagin's rank-1 Sha-finiteness theorem: whenever an analytic continuation
  `L` of `E` satisfies `L 1 = 0` and `deriv L 1 ≠ 0`, `E.tateShafarevich` is finite.

Inside `main`, uniqueness of meromorphic continuations (`HasseWeil.HasMeromorphicContinuation.unique`)
transfers the meromorphic order `0` or `1` at `s = 1` from an arbitrary meromorphic continuation `L`
to the entire continuation `L_an` supplied by `H1`, and translates `analyticOrderAt L_an 1 = 0`
into `L_an 1 ≠ 0` and `analyticOrderAt L_an 1 = 1` into `L_an 1 = 0 ∧ deriv L_an 1 ≠ 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1

open Filter
open scoped Topology

/-- Hasse-Weil analytic continuation over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Kolyvagin's rank-0 Sha-finiteness theorem over `ℚ`: `L(E, 1) ≠ 0 → Finite Ш(E/ℚ)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 ≠ 0 → Finite E.tateShafarevich

/-- Gross-Zagier + Kolyvagin's rank-1 Sha-finiteness theorem over `ℚ`:
`L(E, 1) = 0 ∧ L'(E, 1) ≠ 0 → Finite Ш(E/ℚ)`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 → Finite E.tateShafarevich

lemma analytic_apply_one_ne_zero_of_meromorphicOrderAt_zero
    {E : WeierstrassCurve ℚ} {L L_an : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL_an : HasseWeil.HasAnalyticContinuation E L_an)
    (hord : meromorphicOrderAt L 1 = 0) : L_an 1 ≠ 0 := by
  have heq : L =ᶠ[𝓝[≠] 1] L_an :=
    HasseWeil.HasMeromorphicContinuation.unique hL hL_an.hasMeromorphicContinuation 1
  have hord_an : meromorphicOrderAt L_an 1 = 0 :=
    (meromorphicOrderAt_congr heq).symm.trans hord
  have han0 : analyticOrderAt L_an 1 = 0 := by
    rw [(hL_an.1 1).meromorphicOrderAt_eq] at hord_an
    cases h : analyticOrderAt L_an 1 with
    | top => simp [h] at hord_an
    | coe n =>
      simp [h] at hord_an
      exact_mod_cast hord_an
  exact (hL_an.1 1).analyticOrderAt_eq_zero.mp han0

lemma analytic_simple_zero_of_meromorphicOrderAt_one
    {E : WeierstrassCurve ℚ} {L L_an : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL_an : HasseWeil.HasAnalyticContinuation E L_an)
    (hord : meromorphicOrderAt L 1 = 1) : L_an 1 = 0 ∧ deriv L_an 1 ≠ 0 := by
  have heq : L =ᶠ[𝓝[≠] 1] L_an :=
    HasseWeil.HasMeromorphicContinuation.unique hL hL_an.hasMeromorphicContinuation 1
  have hord_an : meromorphicOrderAt L_an 1 = 1 :=
    (meromorphicOrderAt_congr heq).symm.trans hord
  have han1 : analyticOrderAt L_an 1 = (1 : ℕ) := by
    rw [(hL_an.1 1).meromorphicOrderAt_eq] at hord_an
    cases h : analyticOrderAt L_an 1 with
    | top => simp [h] at hord_an
    | coe n =>
      simp [h] at hord_an
      exact_mod_cast hord_an
  obtain ⟨hlow, hne1⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL_an.1 1)).mp han1
  exact ⟨by simpa using hlow 0 (by norm_num), by simpa using hne1⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1 := by
  intro hcont h0 h1 E _ hL_ex
  obtain ⟨L, hL, hord⟩ := hL_ex
  obtain ⟨L_an, hL_an⟩ := hcont E
  rcases hord with hord0 | hord1
  · exact h0 E L_an hL_an (analytic_apply_one_ne_zero_of_meromorphicOrderAt_zero hL hL_an hord0)
  · obtain ⟨hval0, hder_ne⟩ := analytic_simple_zero_of_meromorphicOrderAt_one hL hL_an hord1
    exact h1 E L_an hL_an hval0 hder_ne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1
