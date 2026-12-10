import Mathlib

namespace OMA.S_mo_129666

/-- Baire Category Theorem: in any complete metric space, a countable intersection of dense
open sets is dense. -/
theorem main :
    ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (f : ℕ → Set X),
      (∀ n, IsOpen (f n)) → (∀ n, Dense (f n)) → Dense (⋂ n, f n) := by
  sorry

end OMA.S_mo_129666
