import Mathlib

namespace OMA.S_mo_93713

/-- Urysohn's Lemma: in a normal topological space, any two disjoint closed sets `s` and `t`
can be separated by a continuous function `f : X → [0, 1]` that is `0` on `s` and `1` on `t`. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] [NormalSpace X] {s t : Set X},
      IsClosed s → IsClosed t → Disjoint s t →
        ∃ f : C(X, ℝ), Set.EqOn f 0 s ∧ Set.EqOn f 1 t ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

end OMA.S_mo_93713
