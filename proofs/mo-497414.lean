import OMAStatements.S_mo_497414

-- 1/x ≥ √3/2 - x²/(6√3) for x > 0, since x³ - 9x + 6√3 = (x - √3)²(x + 2√3); and for unit
-- vectors the three squared distances add up to 9 - ‖p₁ + p₂ + p₃‖².

namespace OMA.P497414

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem tangent (x : ℝ) (hx : 0 < x) :
    Real.sqrt 3 / 2 - x ^ 2 / (6 * Real.sqrt 3) ≤ 1 / x := by
  have h := s3pos
  have key : 0 ≤ x ^ 3 - 9 * x + 6 * Real.sqrt 3 := by
    have e : x ^ 3 - 9 * x + 6 * Real.sqrt 3 = (x - Real.sqrt 3) ^ 2 * (x + 2 * Real.sqrt 3) := by
      linear_combination (3 * x - 2 * Real.sqrt 3) * s3
    rw [e]; positivity
  rw [div_sub_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) hx]
  nlinarith [key, s3]

end OMA.P497414

open OMA.P497414 in
theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p₁ p₂ p₃ h1 h2 h3 h12 h13 h23
  have hd : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), ‖x - y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := fun x y => norm_sub_sq_real x y
  have hs : ‖p₁ + p₂ + p₃‖ ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 + ‖p₃‖ ^ 2 +
      2 * (inner ℝ p₁ p₂ + inner ℝ p₁ p₃ + inner ℝ p₂ p₃) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
  have hsum : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 = 9 - ‖p₁ + p₂ + p₃‖ ^ 2 := by
    rw [hd, hd, hd, hs, h1, h2, h3]; ring
  have ha : 0 < ‖p₁ - p₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h12)
  have hb : 0 < ‖p₁ - p₃‖ := norm_pos_iff.2 (sub_ne_zero.2 h13)
  have hc : 0 < ‖p₂ - p₃‖ := norm_pos_iff.2 (sub_ne_zero.2 h23)
  have ta := tangent _ ha
  have tb := tangent _ hb
  have tc := tangent _ hc
  have h6 : 0 < 6 * Real.sqrt 3 := by have := s3pos; positivity
  have lower : Real.sqrt 3 + ‖p₁ + p₂ + p₃‖ ^ 2 / (6 * Real.sqrt 3) ≤
      1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ := by
    have e : Real.sqrt 3 + ‖p₁ + p₂ + p₃‖ ^ 2 / (6 * Real.sqrt 3) =
        (Real.sqrt 3 / 2 - ‖p₁ - p₂‖ ^ 2 / (6 * Real.sqrt 3)) +
        (Real.sqrt 3 / 2 - ‖p₁ - p₃‖ ^ 2 / (6 * Real.sqrt 3)) +
        (Real.sqrt 3 / 2 - ‖p₂ - p₃‖ ^ 2 / (6 * Real.sqrt 3)) := by
      have hsum' : ‖p₁ + p₂ + p₃‖ ^ 2 = 9 - (‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2) := by
        linarith
      rw [hsum']
      field_simp
      linear_combination (-6 : ℝ) * s3
    rw [e]; linarith
  have hnn : 0 ≤ ‖p₁ + p₂ + p₃‖ ^ 2 / (6 * Real.sqrt 3) := by positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun h0 => ?_⟩⟩
  · have : ‖p₁ + p₂ + p₃‖ ^ 2 / (6 * Real.sqrt 3) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)
    · linarith
  · have hp3 : p₃ = -(p₁ + p₂) := by
      exact eq_neg_of_add_eq_zero_right h0
    have hn : ‖p₁ + p₂‖ ^ 2 = 1 := by rw [← norm_neg, ← hp3, h3]; norm_num
    rw [norm_add_sq_real, h1, h2] at hn
    have hi : inner ℝ p₁ p₂ = -1 / 2 := by linarith
    have da : ‖p₁ - p₂‖ ^ 2 = 3 := by rw [hd, h1, h2, hi]; norm_num
    have db : ‖p₁ - p₃‖ ^ 2 = 3 := by
      rw [hd, h1, h3, hp3, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, h1, hi]
      norm_num
    have dc : ‖p₂ - p₃‖ ^ 2 = 3 := by
      rw [hd, h2, h3, hp3, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, h2,
        real_inner_comm, hi]
      norm_num
    have e3 : ∀ x : ℝ, 0 < x → x ^ 2 = 3 → x = Real.sqrt 3 := by
      intro x hx hx2
      rw [← hx2, Real.sqrt_sq hx.le]
    rw [e3 _ ha da, e3 _ hb db, e3 _ hc dc]
    have := s3pos
    field_simp
    linear_combination (-1 : ℝ) * s3
