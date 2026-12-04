import OMAStatements.S_mo_387120

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ hcoer hlow
  set B : ℝ := 1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2 with hB
  have hBpos : 0 < B := by
    have : 0 < 1 / κ := by positivity
    have h1 : 0 ≤ |a| * ‖M‖ ^ 2 := by positivity
    have h2 : 0 ≤ |c| * ‖M‖ ^ 2 := by positivity
    have h3 : 0 ≤ |b| := abs_nonneg b
    linarith
  have hsym : ∀ x y : F, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ := fun x y => hM x y
  have hbound : ∀ h ∈ D, OMA.S_mo_387120.modifiedInner A C M a b c h h ≤
      B * OMA.S_mo_387120.energy A C M h := by
    intro h hh
    have hl := hlow h hh
    unfold OMA.S_mo_387120.energy at hl ⊢
    unfold OMA.S_mo_387120.modifiedInner
    set P := ‖A h‖ with hP
    set Q := ‖M (M (C h))‖ with hQ
    have hP0 : 0 ≤ P := norm_nonneg _
    have hQ0 : 0 ≤ Q := norm_nonneg _
    have e1 : ⟪h, h⟫_ℝ = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
    have hx : ‖h‖ ^ 2 ≤ (P ^ 2 + Q ^ 2) / κ := by
      rw [le_div_iff₀ hκ]; linarith
    have e2 : ⟪M (A h), M (A h)⟫_ℝ = ‖M (A h)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have n2 : ‖M (A h)‖ ≤ ‖M‖ * P := M.le_opNorm _
    have n2' : ‖M (A h)‖ ^ 2 ≤ ‖M‖ ^ 2 * P ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) n2 2
    have t2 : a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) := by
      have : a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
      have h2 : |a| * ‖M (A h)‖ ^ 2 ≤ |a| * (‖M‖ ^ 2 * P ^ 2) :=
        mul_le_mul_of_nonneg_left n2' (abs_nonneg a)
      have h3 : |a| * (‖M‖ ^ 2 * P ^ 2) ≤ |a| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have e3 : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
      rw [hsym, hsym]
    have i3 : |⟪A h, M (M (C h))⟫_ℝ| ≤ P * Q := abs_real_inner_le_norm _ _
    have t3 : -(b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ)) ≤ |b| * (P ^ 2 + Q ^ 2) := by
      rw [e3]
      have hpq : 2 * (P * Q) ≤ P ^ 2 + Q ^ 2 := by nlinarith [sq_nonneg (P - Q)]
      have : |b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ)| ≤ |b| * (P ^ 2 + Q ^ 2) := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
        calc |⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ|
            ≤ |⟪A h, M (M (C h))⟫_ℝ| + |⟪A h, M (M (C h))⟫_ℝ| := abs_add_le _ _
          _ ≤ P * Q + P * Q := add_le_add i3 i3
          _ ≤ P ^ 2 + Q ^ 2 := by linarith
      have := neg_abs_le (b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ))
      linarith
    have e4 : ⟪M (M (M (C h))), M (M (M (C h)))⟫_ℝ = ‖M (M (M (C h)))‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    have n4 : ‖M (M (M (C h)))‖ ≤ ‖M‖ * Q := M.le_opNorm _
    have n4' : ‖M (M (M (C h)))‖ ^ 2 ≤ ‖M‖ ^ 2 * Q ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) n4 2
    have t4 : c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) := by
      have : c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have h2 : |c| * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * (‖M‖ ^ 2 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left n4' (abs_nonneg c)
      have h3 : |c| * (‖M‖ ^ 2 * Q ^ 2) ≤ |c| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have hBE : B * (P ^ 2 + Q ^ 2) = (P ^ 2 + Q ^ 2) / κ + |a| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) +
        |b| * (P ^ 2 + Q ^ 2) + |c| * ‖M‖ ^ 2 * (P ^ 2 + Q ^ 2) := by
      rw [hB]; ring
    rw [e1, e2, e4, hBE]
    linarith
  refine ⟨K / B, div_pos hK hBpos, fun h hh => ?_⟩
  calc K / B * OMA.S_mo_387120.modifiedInner A C M a b c h h
      ≤ K / B * (B * OMA.S_mo_387120.energy A C M h) :=
        mul_le_mul_of_nonneg_left (hbound h hh) (div_pos hK hBpos).le
    _ = K * OMA.S_mo_387120.energy A C M h := by field_simp
    _ ≤ _ := hcoer h hh
