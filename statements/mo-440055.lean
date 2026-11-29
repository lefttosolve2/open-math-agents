import Mathlib

/-! The fractional parts of successive doublings of √2 have at least two
distinct limit points.

Source: https://mathoverflow.net/questions/440055
-/

namespace OMA.S_mo_440055

open Filter

theorem main :
    ∃ a b : ℝ, a ≠ b ∧
      MapClusterPt a atTop (fun n : ℕ => Int.fract (2 ^ n * Real.sqrt 2)) ∧
      MapClusterPt b atTop (fun n : ℕ => Int.fract (2 ^ n * Real.sqrt 2)) := by sorry

end OMA.S_mo_440055
