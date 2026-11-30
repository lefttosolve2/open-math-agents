import Mathlib

/-!
# The polar-line construction for the three-circle Apollonius problem

John Mangual and Futurologist, MathOverflow.
https://mathoverflow.net/questions/244475

An oriented circle is given by its two center coordinates and signed radius,
with radius zero allowed for point cycles. Oriented contact is the equality
of squared center distance and squared signed-radius difference. The
normalized circle chart in the Lie quadric uses first coordinate one.
For three independent circle lifts the polar line is the projectivization
of a two-dimensional vector space. Its quadric section in the circle chart
gives exactly the common oriented contacts.
-/

namespace OMA.S_mo_244475

abbrev Cycle := ℝ × ℝ × ℝ
abbrev LieCoordinates := ℝ × ℝ × ℝ × ℝ × ℝ

def contact (c d : Cycle) : Prop :=
  (c.1 - d.1)^2 + (c.2.1 - d.2.1)^2 = (c.2.2 - d.2.2)^2

def lift (c : Cycle) : LieCoordinates :=
  (1, c.1, c.2.1, c.2.2, c.1^2 + c.2.1^2 - c.2.2^2)

def lieForm : LinearMap.BilinForm ℝ LieCoordinates :=
  LinearMap.mk₂ ℝ
    (fun v w => 2 * (v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 - v.2.2.2.1 * w.2.2.2.1)
      - v.1 * w.2.2.2.2 - v.2.2.2.2 * w.1)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)

def polarSpace (c : Fin 3 → Cycle) : Submodule ℝ LieCoordinates :=
  lieForm.orthogonal (Submodule.span ℝ (Set.range (lift ∘ c)))

theorem main :
    ∀ c : Fin 3 → Cycle,
      (LinearIndependent ℝ (lift ∘ c) → Module.finrank ℝ (polarSpace c) = 2) ∧
      lift '' {d | ∀ i, contact (c i) d} =
        {v | v.1 = 1 ∧ lieForm v v = 0 ∧ v ∈ polarSpace c} := by
  sorry

end OMA.S_mo_244475
