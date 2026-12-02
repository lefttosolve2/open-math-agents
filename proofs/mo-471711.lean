import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x1 y1 z1 x2 y2 z2 hx1 hy1 hx2 hy2 hA hC
  intro u v w
  have hu : u = -((y2⁻¹ * x2 - y1⁻¹ * x1)⁻¹ * (y2⁻¹ * z2 - y1⁻¹ * z1)) := rfl
  have hv : v = -((x2⁻¹ * y2 - x1⁻¹ * y1)⁻¹ * (x2⁻¹ * z2 - x1⁻¹ * z1)) := rfl
  have hw : w = 1 := rfl
  clear_value u v w
  have hAu : (y2⁻¹ * x2 - y1⁻¹ * x1) * u + (y2⁻¹ * z2 - y1⁻¹ * z1) = 0 := by
    rw [hu, mul_neg, ← mul_assoc, mul_inv_cancel₀ hA, one_mul, neg_add_cancel]
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = -(y1⁻¹ * (x1 * u + z1)) := ⟨_, rfl⟩
  have e1 : y1 * v' + z1 = -(x1 * u) := by
    rw [hv', mul_neg, ← mul_assoc, mul_inv_cancel₀ hy1, one_mul]
    abel
  have h3 : y2⁻¹ * (x2 * u + z2) = y1⁻¹ * (x1 * u + z1) := by
    rw [← sub_eq_zero, ← hAu]
    noncomm_ring
  have e2 : y2 * v' + z2 = -(x2 * u) := by
    rw [hv', ← h3, mul_neg, ← mul_assoc, mul_inv_cancel₀ hy2, one_mul]
    abel
  have hCv : (x2⁻¹ * y2 - x1⁻¹ * y1) * v' + (x2⁻¹ * z2 - x1⁻¹ * z1) = 0 := by
    have e : (x2⁻¹ * y2 - x1⁻¹ * y1) * v' + (x2⁻¹ * z2 - x1⁻¹ * z1)
        = x2⁻¹ * (y2 * v' + z2) - x1⁻¹ * (y1 * v' + z1) := by noncomm_ring
    rw [e, e2, e1, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx2,
      inv_mul_cancel₀ hx1, one_mul]
    abel
  have hvv : v = v' := by
    have h4 : (x2⁻¹ * y2 - x1⁻¹ * y1) * v' = -(x2⁻¹ * z2 - x1⁻¹ * z1) :=
      eq_neg_of_add_eq_zero_left hCv
    have hD : (x2⁻¹ * z2 - x1⁻¹ * z1) = -((x2⁻¹ * y2 - x1⁻¹ * y1) * v') := by
      rw [h4, neg_neg]
    rw [hv, hD, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  rw [hvv, hw, mul_one, mul_one]
  constructor
  · rw [add_assoc, e1, add_neg_cancel]
  · rw [add_assoc, e2, add_neg_cancel]
