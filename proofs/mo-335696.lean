import OMAStatements.S_mo_335696

open OMA.S_mo_335696

private theorem repeated_of_b_ne_zero
    (a b c r : ℝ) (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (hb : b ≠ 0)
    (h₁ : a * x₁ + b * y₁ = c)
    (h₂ : a * x₂ + b * y₂ = c)
    (h₃ : a * x₃ + b * y₃ = c)
    (s₁ : x₁ ^ 2 + y₁ ^ 2 = r ^ 2)
    (s₂ : x₂ ^ 2 + y₂ ^ 2 = r ^ 2)
    (s₃ : x₃ ^ 2 + y₃ ^ 2 = r ^ 2) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = x₃ ∧ y₁ = y₃) ∨
      (x₂ = x₃ ∧ y₂ = y₃) := by
  by_cases hx12 : x₁ = x₂
  · left
    refine ⟨hx12, ?_⟩
    apply mul_left_cancel₀ hb
    rw [hx12] at h₁
    linarith
  by_cases hx13 : x₁ = x₃
  · right
    left
    refine ⟨hx13, ?_⟩
    apply mul_left_cancel₀ hb
    rw [hx13] at h₁
    linarith
  right
  right
  have hby₁ : b * y₁ = c - a * x₁ := by linarith
  have hby₂ : b * y₂ = c - a * x₂ := by linarith
  have hby₃ : b * y₃ = c - a * x₃ := by linarith
  have hQ₁ :
      (a ^ 2 + b ^ 2) * x₁ ^ 2 - 2 * a * c * x₁ +
        (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
    linear_combination b ^ 2 * s₁ -
      (b * y₁ + (c - a * x₁)) * hby₁
  have hQ₂ :
      (a ^ 2 + b ^ 2) * x₂ ^ 2 - 2 * a * c * x₂ +
        (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
    linear_combination b ^ 2 * s₂ -
      (b * y₂ + (c - a * x₂)) * hby₂
  have hQ₃ :
      (a ^ 2 + b ^ 2) * x₃ ^ 2 - 2 * a * c * x₃ +
        (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
    linear_combination b ^ 2 * s₃ -
      (b * y₃ + (c - a * x₃)) * hby₃
  have hfac12 :
      (x₁ - x₂) *
        ((a ^ 2 + b ^ 2) * (x₁ + x₂) - 2 * a * c) = 0 := by
    linear_combination hQ₁ - hQ₂
  have hfac13 :
      (x₁ - x₃) *
        ((a ^ 2 + b ^ 2) * (x₁ + x₃) - 2 * a * c) = 0 := by
    linear_combination hQ₁ - hQ₃
  have hB12 : (a ^ 2 + b ^ 2) * (x₁ + x₂) - 2 * a * c = 0 := by
    rcases mul_eq_zero.mp hfac12 with hzero | hfactor
    · exact (hx12 (sub_eq_zero.mp hzero)).elim
    · exact hfactor
  have hB13 : (a ^ 2 + b ^ 2) * (x₁ + x₃) - 2 * a * c = 0 := by
    rcases mul_eq_zero.mp hfac13 with hzero | hfactor
    · exact (hx13 (sub_eq_zero.mp hzero)).elim
    · exact hfactor
  have hprod : (a ^ 2 + b ^ 2) * (x₂ - x₃) = 0 := by
    linear_combination hB12 - hB13
  have hSpos : 0 < a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hS : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hSpos
  have hx23 : x₂ = x₃ := by
    rcases mul_eq_zero.mp hprod with hzero | hdiff
    · exact (hS hzero).elim
    · exact sub_eq_zero.mp hdiff
  refine ⟨hx23, ?_⟩
  apply mul_left_cancel₀ hb
  rw [hx23] at h₂
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab h₁ h₂ h₃ s₁ s₂ s₃
  rcases hab with ha | hb
  · have h := repeated_of_b_ne_zero b a c r y₁ x₁ y₂ x₂ y₃ x₃ ha
      (by nlinarith [h₁]) (by nlinarith [h₂]) (by nlinarith [h₃])
      (by nlinarith [s₁]) (by nlinarith [s₂]) (by nlinarith [s₃])
    rcases h with h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · exact repeated_of_b_ne_zero a b c r x₁ y₁ x₂ y₂ x₃ y₃ hb
      h₁ h₂ h₃ s₁ s₂ s₃
