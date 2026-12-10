import Mathlib

namespace OMA.S_mo_178438

/-- Extreme Value Theorem: every continuous real-valued function on a nonempty compact
subset `s` of a topological space attains its maximum on `s`. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℝ},
      IsCompact s → s.Nonempty → ContinuousOn f s → ∃ x ∈ s, IsMaxOn f s x := by
  sorry

end OMA.S_mo_178438
