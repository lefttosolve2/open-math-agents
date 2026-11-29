import Mathlib

/-!
# Isometries between unit spheres of Banach spaces

Source: https://mathoverflow.net/questions/355567
Credit: @petepp2

Suppose that `X` and `Y` are Banach spaces with unit spheres `S_X`, `S_Y`, and that `f` is an onto
isometry between `S_X` and `S_Y`. Does it follow that `X` and `Y` are isometric? (This is a weak
form of Tingley's problem, which asks whether `f` extends to a linear isometry.)

We state the positive answer for real Banach spaces: `X` and `Y` are then linearly isometric
(by the Mazur–Ulam theorem, isometric and linearly isometric agree for real normed spaces).
-/

namespace OMA.S_mo_355567

/-- MathOverflow 355567: an onto isometry between the unit spheres of two real Banach spaces
forces the spaces to be (linearly) isometric. -/
theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : Metric.sphere (0 : X) 1 → Metric.sphere (0 : Y) 1),
    Isometry f → Function.Surjective f → Nonempty (X ≃ₗᵢ[ℝ] Y) := by
  sorry

end OMA.S_mo_355567
