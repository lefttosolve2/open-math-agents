import Mathlib

/-!
# Connected components of a real quadric of prescribed signature

MathOverflow question 168669, the component-count part of Q3.
https://mathoverflow.net/questions/168669

In diagonal coordinates the level-one quadric of signature (p,q) is
homeomorphic to the unit sphere in the positive coordinates times the
Euclidean space of negative coordinates. It has zero, two, or one connected
components according as p is zero, one, or at least two.
-/

namespace OMA.S_mo_168669

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Quadric (p q : ℕ) :=
  {z : E p × E q // ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = 1}

abbrev UnitSphere (p : ℕ) := Metric.sphere (0 : E p) 1

theorem main : ∀ p q : ℕ,
    Nonempty (Quadric p q ≃ₜ (UnitSphere p × E q)) ∧
    Nat.card (ConnectedComponents (Quadric p q)) =
      if p = 0 then 0 else if p = 1 then 2 else 1 := by
  sorry

end OMA.S_mo_168669
