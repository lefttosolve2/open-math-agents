import OMAStatements.S_mo_72801
import Mathlib

/-!
# Eigenvectors of a two-point interpolation matrix (MathOverflow 72801)

Proves all five rational identities directly from `x₁ ≠ x₂` and `x₁ ≠ y₁`
via `sub_ne_zero.mpr`, `field_simp`, and `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ h12 h1y
  have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
  have h2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h3 : x₁ - y₁ ≠ 0 := sub_ne_zero.mpr h1y
  refine ⟨?_, ?_, ?_, ?_, h3⟩
  · field_simp [h1, h2]
    ring
  · field_simp [h1, h2]
    ring
  · field_simp [h1, h2]
    ring
  · field_simp [h1, h2]
    ring
