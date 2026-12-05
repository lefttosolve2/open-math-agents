import OMAStatements.S_mo_471711
open OMA.S_mo_471711
namespace OMAAux_S_mo_471711

theorem main_aux : ∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
    x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
    y₂⁻¹ * x₂ - y₁⁻¹ * x₁ ≠ 0 → x₂⁻¹ * y₂ - x₁⁻¹ * y₁ ≠ 0 →
    let u := -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁))
    let v := -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁))
    let w : K := 1
    x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0  := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ hA hB u v w
  have hu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    simp only [u, mul_neg, mul_inv_cancel_left₀ hA]
  set t := -(y₁⁻¹ * (x₁ * u + z₁)) with ht
  have t1 : y₁ * t = -(x₁ * u + z₁) := by
    rw [ht, mul_neg, mul_inv_cancel_left₀ hy₁]
  have eq2 : y₂⁻¹ * (x₂ * u + z₂) = y₁⁻¹ * (x₁ * u + z₁) := by
    rw [← sub_eq_zero]
    have e : y₂⁻¹ * (x₂ * u + z₂) - y₁⁻¹ * (x₁ * u + z₁) =
        (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u + (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
      rw [mul_add, mul_add, sub_mul, mul_assoc, mul_assoc]
      abel
    rw [e, hu, neg_add_cancel]
  have t2 : y₂ * t = -(x₂ * u + z₂) := by
    rw [ht, ← eq2, mul_neg, mul_inv_cancel_left₀ hy₂]
  have a1 : x₁⁻¹ * (y₁ * t) = -(u + x₁⁻¹ * z₁) := by
    rw [t1, mul_neg, mul_add, inv_mul_cancel_left₀ hx₁]
  have a2 : x₂⁻¹ * (y₂ * t) = -(u + x₂⁻¹ * z₂) := by
    rw [t2, mul_neg, mul_add, inv_mul_cancel_left₀ hx₂]
  have hBt : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * t = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    rw [sub_mul, mul_assoc, mul_assoc, a1, a2]
    abel
  have hv : v = t := by
    simp only [v]
    rw [← mul_neg, ← hBt, inv_mul_cancel_left₀ hB]
  refine ⟨?_, ?_⟩
  · rw [hv, t1]
    simp only [w, mul_one]
    abel
  · rw [hv, t2]
    simp only [w, mul_one]
    abel
end OMAAux_S_mo_471711

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by exact @OMAAux_S_mo_471711.main_aux
