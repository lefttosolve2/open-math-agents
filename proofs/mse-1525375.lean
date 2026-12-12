import OMAStatements.S_mse_1525375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1525375.main := by
  intro a₁ a₂ b₁ b₂ k l hkl hD
  rw [← Int.isCoprime_iff_gcd_eq_one] at hkl ⊢
  obtain ⟨u, v, huv⟩ := hkl
  exact ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, by linear_combination (u * k + v * l) * hD + huv⟩
