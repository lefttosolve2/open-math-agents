import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx1 hy1 hx2 hy2 ha hb
  dsimp only
  simp only [mul_one]
  set A := y₂⁻¹ * x₂ - y₁⁻¹ * x₁ with hA
  set Cc := y₂⁻¹ * z₂ - y₁⁻¹ * z₁ with hCc
  set B := x₂⁻¹ * y₂ - x₁⁻¹ * y₁ with hB
  set Dd := x₂⁻¹ * z₂ - x₁⁻¹ * z₁ with hDd
  clear_value A Cc B Dd
  generalize hu : -(A⁻¹ * Cc) = u
  have hAu : A * u = -Cc := by rw [← hu, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = -(y₁⁻¹ * (x₁ * u + z₁)) := ⟨_, rfl⟩
  have E1 : x₁ * u + y₁ * v0 + z₁ = 0 := by
    rw [hv0, mul_neg, ← mul_assoc, mul_inv_cancel₀ hy1, one_mul]; abel
  have E2 : x₂ * u + y₂ * v0 + z₂ = 0 := by
    have h22 : y₂ * y₂⁻¹ = 1 := mul_inv_cancel₀ hy2
    have : x₂ * u + y₂ * v0 + z₂ = y₂ * (A * u + Cc) := by
      calc x₂ * u + y₂ * v0 + z₂ = (y₂ * y₂⁻¹) * x₂ * u + y₂ * v0 + (y₂ * y₂⁻¹) * z₂ := by
            rw [h22, one_mul, one_mul]
        _ = y₂ * (A * u + Cc) := by rw [hv0, hA, hCc]; noncomm_ring
    rw [this, hAu, neg_add_cancel, mul_zero]
  have G : ∀ (x y z : K), x ≠ 0 → x * u + y * v0 + z = 0 → u + x⁻¹ * y * v0 + x⁻¹ * z = 0 := by
    intro x y z hx hE
    calc u + x⁻¹ * y * v0 + x⁻¹ * z = (x⁻¹ * x) * u + x⁻¹ * y * v0 + x⁻¹ * z := by
          rw [inv_mul_cancel₀ hx, one_mul]
      _ = x⁻¹ * (x * u + y * v0 + z) := by noncomm_ring
      _ = 0 := by rw [hE, mul_zero]
  have G1 := G x₁ y₁ z₁ hx1 E1
  have G2 := G x₂ y₂ z₂ hx2 E2
  have F : B * v0 = -Dd := by
    calc B * v0 = (u + x₂⁻¹ * y₂ * v0 + x₂⁻¹ * z₂) - (u + x₁⁻¹ * y₁ * v0 + x₁⁻¹ * z₁) - Dd := by
          rw [hB, hDd]; noncomm_ring
      _ = -Dd := by rw [G1, G2]; abel
  have hv : -(B⁻¹ * Dd) = v0 := by
    rw [show Dd = -(B * v0) by rw [F, neg_neg], mul_neg, neg_neg, ← mul_assoc,
      inv_mul_cancel₀ hb, one_mul]
  rw [hv]
  exact ⟨E1, E2⟩
