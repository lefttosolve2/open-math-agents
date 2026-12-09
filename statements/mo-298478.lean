import Mathlib

open scoped NNReal
namespace OMA.S_mo_298478

/-- Every Lipschitz self-map of a compact subset of real C(K) extends
to all of C(K) with the same Lipschitz bound. -/
theorem main :
    ∀ (K : Type) [MetricSpace K] [CompactSpace K]
      (S : Set C(K, ℝ)), IsCompact S →
      ∀ (f : S → S) (L : ℝ≥0), LipschitzWith L f →
        ∃ F : C(K, ℝ) → C(K, ℝ), LipschitzWith L F ∧ ∀ a : S, F a = f a := by
  sorry

end OMA.S_mo_298478
