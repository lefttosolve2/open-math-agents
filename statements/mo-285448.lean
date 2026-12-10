import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Error term for Vinogradov's three prime theorem

Source: https://mathoverflow.net/questions/285448
Credit: @BigBastid

We use the standard odd-`N` reading of the question. Its positive lower bound
for the singular series excludes even `N`, for which the factor at `2` vanishes.
-/

namespace OMA.S_mo_285448

open scoped BigOperators Topology

noncomputable def weightedCount (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a - 1),
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
      ArithmeticFunction.vonMangoldt (N - a - b)

noncomputable def singularSeries (N : ℕ) : ℝ :=
  ∏' p : ℕ,
    if p.Prime then
      if p ∣ N then 1 - (((p : ℝ) - 1) ^ (2 : ℕ))⁻¹
      else 1 + (((p : ℝ) - 1) ^ (3 : ℕ))⁻¹
    else 1

theorem main :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Odd N →
        |weightedCount N - (1 / 2 : ℝ) * singularSeries N * (N : ℝ) ^ 2| ≤
          C * Real.rpow (N : ℝ) (2 - δ) := by
  sorry

end OMA.S_mo_285448