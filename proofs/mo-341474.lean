import OMAStatements.S_mo_341474

open EuclideanGeometry

lemma mo341474_acute {x y : EuclideanSpace ℝ (Fin 2)} (h : 0 < inner ℝ x y) :
    InnerProductGeometry.angle x y < Real.pi / 2 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  unfold InnerProductGeometry.angle
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos h (mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy))

lemma mo341474_obtuse {x y : EuclideanSpace ℝ (Fin 2)} (h : inner ℝ x y < 0) :
    Real.pi / 2 < InnerProductGeometry.angle x y := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  unfold InnerProductGeometry.angle
  rw [← not_le, Real.arccos_le_pi_div_two, not_le]
  exact div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy))

lemma mo341474_mid (a b C : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (a + C) (b + C) = ((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem OMA.solution : type_of% @OMA.S_mo_341474.main := by
  intro A B C hAC hBC hang
  obtain ⟨a, rfl⟩ : ∃ a, A = a + C := ⟨A - C, by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + C := ⟨B - C, by simp⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hAC
  have hb : b ≠ 0 := by rintro rfl; simp at hBC
  have hab : inner ℝ a b = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simpa [EuclideanGeometry.angle] using hang
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  rw [mo341474_mid]
  -- the six vectors
  have e1 : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C -ᵥ (a + C) = (1/2 : ℝ) • b - (1/2 : ℝ) • a := by
    rw [vsub_eq_sub]; module
  have e2 : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C -ᵥ (b + C) = (1/2 : ℝ) • a - (1/2 : ℝ) • b := by
    rw [vsub_eq_sub]; module
  have e3 : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C -ᵥ C = (1/2 : ℝ) • a + (1/2 : ℝ) • b := by
    rw [vsub_eq_sub]; module
  have e4 : (a + C) -ᵥ (((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C) = (1/2 : ℝ) • a - (1/2 : ℝ) • b := by
    rw [vsub_eq_sub]; module
  have e5 : (b + C) -ᵥ (((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C) = (1/2 : ℝ) • b - (1/2 : ℝ) • a := by
    rw [vsub_eq_sub]; module
  have e6 : C -ᵥ (((1/2 : ℝ) • a + (1/2 : ℝ) • b) + C) = -((1/2 : ℝ) • a + (1/2 : ℝ) • b) := by
    rw [vsub_eq_sub]; module
  have e7 : C -ᵥ (a + C) = -a := by rw [vsub_eq_sub]; module
  have e8 : C -ᵥ (b + C) = -b := by rw [vsub_eq_sub]; module
  have e9 : (a + C) -ᵥ C = a := by rw [vsub_eq_sub]; module
  have e10 : (b + C) -ᵥ C = b := by rw [vsub_eq_sub]; module
  have haa := real_inner_self_eq_norm_sq a
  have hbb := real_inner_self_eq_norm_sq b
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [dist_eq_norm_vsub, dist_eq_norm_vsub, e1, e3,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hab, hba]
    ring
  · rw [dist_eq_norm_vsub, dist_eq_norm_vsub, e2, e3,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hab, hba]
    ring
  · intro hne
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, e7, e8, norm_neg, norm_neg] at hne
    simp only [OMA.S_mo_341474.IsAcute, OMA.S_mo_341474.IsObtuse, EuclideanGeometry.angle,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    -- base angle inner products
    have i1 : 0 < inner ℝ ((1/2 : ℝ) • b - (1/2 : ℝ) • a) (-a) := by
      simp only [inner_sub_left, inner_neg_right, real_inner_smul_left, hab, hba, haa, hbb]
      nlinarith
    have i2 : 0 < inner ℝ a ((1/2 : ℝ) • a + (1/2 : ℝ) • b) := by
      simp only [inner_add_right, real_inner_smul_right, hab, hba, haa, hbb]
      nlinarith
    have i3 : 0 < inner ℝ ((1/2 : ℝ) • a - (1/2 : ℝ) • b) (-b) := by
      simp only [inner_sub_left, inner_neg_right, real_inner_smul_left, hab, hba, haa, hbb]
      nlinarith
    have i4 : 0 < inner ℝ b ((1/2 : ℝ) • a + (1/2 : ℝ) • b) := by
      simp only [inner_add_right, real_inner_smul_right, hab, hba, haa, hbb]
      nlinarith
    have apexA : inner ℝ ((1/2 : ℝ) • a - (1/2 : ℝ) • b) (-((1/2 : ℝ) • a + (1/2 : ℝ) • b))
        = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 4 := by
      simp only [inner_sub_left, inner_neg_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hab, hba, haa, hbb]
      ring
    have apexB : inner ℝ ((1/2 : ℝ) • b - (1/2 : ℝ) • a) (-((1/2 : ℝ) • a + (1/2 : ℝ) • b))
        = (‖a‖ ^ 2 - ‖b‖ ^ 2) / 4 := by
      simp only [inner_sub_left, inner_neg_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hab, hba, haa, hbb]
      ring
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsq : ‖a‖ ^ 2 < ‖b‖ ^ 2 := by nlinarith
      left
      refine ⟨⟨mo341474_acute i1, mo341474_acute ?_, mo341474_acute i2⟩, Or.inr (Or.inl ?_)⟩
      · rw [apexA]; linarith
      · apply mo341474_obtuse; rw [apexB]; linarith
    · have hsq : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by nlinarith
      right
      refine ⟨Or.inr (Or.inl ?_), ⟨mo341474_acute i3, mo341474_acute ?_, mo341474_acute i4⟩⟩
      · apply mo341474_obtuse; rw [apexA]; linarith
      · rw [apexB]; linarith
