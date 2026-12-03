import OMAStatements.S_mo_338752

namespace OMA.P_mo_338752

open OMA.S_mo_338752

theorem solution : ∀ a b t u : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
    ((∀ z : ℂ, a*(b*z+u)+t = b*(a*z+t)+u) ↔ (a-1)*u = (b-1)*t) ∧
    (a ≠ 1 → (a-1)*u = (b-1)*t → ∃ z : ℂ, a*z+t=z ∧ b*z+u=z) ∧
    (∀ z w : ℂ, dist (a*z+t) (a*w+t) = dist z w ∧
      dist (b*z+u) (b*w+u) = dist z w) := by
  intro a b t u ha hb
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 := h 0
      linear_combination h0
    · intro h z
      linear_combination h
  · intro ha1 h
    have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    refine ⟨-t / (a - 1), ?_, ?_⟩
    · field_simp [hne]
      ring
    · have hmul : b * (-t / (a - 1)) + u = (-b * t + u * (a - 1)) / (a - 1) := by
        field_simp [hne]
      rw [hmul, eq_div_iff hne, div_mul_cancel₀ _ hne]
      linear_combination h
  · intro z w
    constructor
    · rw [dist_eq_norm, dist_eq_norm]
      have : (a * z + t) - (a * w + t) = a * (z - w) := by ring
      rw [this, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm]
      have : (b * z + u) - (b * w + u) = b * (z - w) := by ring
      rw [this, norm_mul, hb, one_mul]

end OMA.P_mo_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := OMA.P_mo_338752.solution
