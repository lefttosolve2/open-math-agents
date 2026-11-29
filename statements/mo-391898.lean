import Mathlib

/-!
# An affine construction for the prescribed distance ratio

Source: https://mathoverflow.net/questions/391898
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For a chosen point D on the circumcircle and its affine coordinates
relative to A, B, and C, the construction places E on AB and F on AC.
E lies between D and F with EF equal to k times ED.
-/

namespace OMA.S_mo_391898

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main (A B C D : Plane) (u v k : ℝ) (hk : 0 < k)
    (hD : D = A + u • (B-A) + v • (C-A)) :
    ∃ E F : Plane,
      E = A + (k*u/(1+k)) • (B-A) ∧ F = A - (k*v) • (C-A) ∧
      F-E = (-k) • (D-E) ∧ (D ≠ E → ‖F-E‖ / ‖D-E‖ = k) := by
  sorry

end OMA.S_mo_391898