import Mathlib

namespace OMA.S_mo_95257

/-- Urysohn's Lemma: in a normal topological space `X`, any two disjoint closed sets `s` and `t`
can be separated by a continuous function `f : C(X, ℝ)` taking values in `[0, 1]`. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] [NormalSpace X] {s t : Set X},
      IsClosed s → IsClosed t → Disjoint s t →
      ∃ f : C(X, ℝ), Set.EqOn f 0 s ∧ Set.EqOn f 1 t ∧ ∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

end OMA.S_mo_95257
