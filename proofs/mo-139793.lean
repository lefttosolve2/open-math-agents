import OMAStatements.S_mo_139793
import Mathlib.Tactic

/-!
# Proof for MO 139793 (Twisted similarity preserves the twisted product up to conjugation)

Expanding `σ (u⁻¹ * a * σ u) = (σ u)⁻¹ * σ a * u` using the involutive automorphism `σ`
cancels `σ u * (σ u)⁻¹` and leaves `u⁻¹ * (a * σ a) * u`.
-/

/-- Proves `OMA.S_mo_139793.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ hσ a u
  simp [map_mul, map_inv, hσ, mul_assoc]
