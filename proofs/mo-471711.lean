import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ hD hE u v w
  have hu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    show (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) *
      -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) = _
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hv : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    show (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) *
      -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) = _
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hE, one_mul]
  have hw : w = 1 := rfl
  clear_value u v w
  subst hw
  rw [mul_one, mul_one]
  -- the second coordinate forced by the first equation
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = -(y₁⁻¹ * (x₁ * u + z₁)) := ⟨_, rfl⟩
  have e1 : x₁ * u + y₁ * v' + z₁ = 0 := by
    rw [hv', mul_neg, mul_inv_cancel_left₀ hy₁]
    abel
  have e2 : x₂ * u + y₂ * v' + z₂ = 0 := by
    have k : y₂⁻¹ * (x₂ * u + y₂ * v' + z₂)
        = (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u + (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
      rw [mul_add, mul_add, inv_mul_cancel_left₀ hy₂, hv']
      noncomm_ring
    rw [hu, neg_add_cancel] at k
    have k2 := congrArg (fun t => y₂ * t) k
    simp only [mul_zero, mul_inv_cancel_left₀ hy₂] at k2
    exact k2
  -- v' also satisfies the defining equation of v
  have f1 : u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁ = 0 := by
    have k := congrArg (fun t => x₁⁻¹ * t) e1
    simp only [mul_add, mul_zero, inv_mul_cancel_left₀ hx₁] at k
    rw [mul_assoc]
    exact k
  have f2 : u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂ = 0 := by
    have k := congrArg (fun t => x₂⁻¹ * t) e2
    simp only [mul_add, mul_zero, inv_mul_cancel_left₀ hx₂] at k
    rw [mul_assoc]
    exact k
  have hv2 : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    have k : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' + (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)
        = (u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂) - (u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁) := by
      noncomm_ring
    rw [f1, f2, sub_zero] at k
    exact eq_neg_of_add_eq_zero_left k
  have hvv : v' = v := mul_left_cancel₀ hE (hv2.trans hv.symm)
  rw [← hvv]
  exact ⟨e1, e2⟩
