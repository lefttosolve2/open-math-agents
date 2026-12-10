import Mathlib

namespace OMA.S_mo_45844

/-- Hahn–Banach Theorem: every continuous linear functional on a subspace of a real normed space
extends to a continuous linear functional on the whole space with the same operator norm. -/
theorem main :
    ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (p : Subspace ℝ E) (f : StrongDual ℝ p),
      ∃ g : StrongDual ℝ E, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  sorry

end OMA.S_mo_45844
