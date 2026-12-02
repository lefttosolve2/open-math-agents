import Mathlib

/-!
# Minkowski's convex body theorem

The question asks whether the bound in Minkowski's theorem improves for linear images of `L_p` balls.
It states the theorem for `ℤⁿ`: a compact convex set `K = -K` of volume at least `2ⁿ` contains a
nonzero integral vector. Formalized here: Minkowski's theorem in its lattice form, of which that is
the case `L = ℤⁿ`, `F = [0,1)ⁿ`: for a discrete subgroup `L` of a finite-dimensional real space with
a fundamental domain `F`, a compact convex symmetric set `s` with `μ F * 2ⁿ ≤ μ s` contains a
nonzero point of `L`.

Source: https://mathoverflow.net/questions/132165
-/

namespace OMA.S_mo_132165

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (L : AddSubgroup E) [Countable L] [DiscreteTopology L] (F s : Set E),
    MeasureTheory.IsAddFundamentalDomain L F μ → (∀ x ∈ s, -x ∈ s) → Convex ℝ s → IsCompact s →
    μ F * 2 ^ Module.finrank ℝ E ≤ μ s → ∃ x : L, x ≠ 0 ∧ (x : E) ∈ s := by
  sorry

end OMA.S_mo_132165
