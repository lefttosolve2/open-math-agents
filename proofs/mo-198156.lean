import OMAStatements.S_mo_198156
import Mathlib

/-!
# Degree-One Circle Reflection with Two Fixed Points

The reflection `(x, y) ↦ (x, -y)` on `ℝ × ℝ` is injective, preserves the unit circle
`x^2 + y^2 = 1`, and fixes a point `(x, y)` on the unit circle if and only if `(x, y) = (±1, 0)`.
-/

/-- The reflection `(x, y) ↦ (x, -y)` is injective, preserves `x^2 + y^2 = 1`, and fixes
exactly `(1, 0)` and `(-1, 0)` on the unit circle. -/
theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext
    · exact h.1
    · linarith [h.2]
  · intro x y hcirc
    refine ⟨by linarith [show x ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 by ring], ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      have hx2 : x ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hx2 with rfl | rfl <;> simp [hy0]
    · rintro ⟨_, rfl⟩
      simp
