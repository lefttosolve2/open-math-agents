import OMAStatements.S_mo_355567

open scoped RealInnerProductSpace
open OMA.S_mo_355567 (Sphere)

private noncomputable def unitDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : Sphere E :=
  ⟨(‖x‖⁻¹ : ℝ) • x, norm_smul_inv_norm hx⟩

private theorem norm_smul_unitDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : ‖x‖ • (unitDirection x hx).val = x := by
  change ‖x‖ • ((‖x‖⁻¹ : ℝ) • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_355567.main := by
  intro X Y _ _ _ _ f hf hsurj
  classical
  let F : X → Y := fun x =>
    if hx : x = 0 then 0 else ‖x‖ • (f (unitDirection x hx)).val
  have hzero : F 0 = 0 := dif_pos rfl
  have hF (x : X) (hx : x ≠ 0) :
      F x = ‖x‖ • (f (unitDirection x hx)).val := dif_neg hx
  have hnorm (x : X) : ‖F x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx, hzero]
    · rw [hF x hx, norm_smul, (f (unitDirection x hx)).property, mul_one,
        Real.norm_of_nonneg (norm_nonneg x)]
  have hsphere (x y : Sphere X) : ⟪(f x).val, (f y).val⟫ = ⟪x.val, y.val⟫ := by
    have hd := hf.dist_eq x y
    change dist (f x).val (f y).val = dist x.val y.val at hd
    simp only [dist_eq_norm] at hd
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      x.property, y.property, (f x).property, (f y).property, hd]
  have hinner (x y : X) : ⟪F x, F y⟫ = ⟪x, y⟫ := by
    by_cases hx : x = 0
    · simp [hx, hzero]
    by_cases hy : y = 0
    · simp [hy, hzero]
    calc
      ⟪F x, F y⟫ =
          ⟪‖x‖ • (unitDirection x hx).val, ‖y‖ • (unitDirection y hy).val⟫ := by
        simp only [hF x hx, hF y hy, real_inner_smul_left, real_inner_smul_right, hsphere]
      _ = ⟪x, y⟫ := by rw [norm_smul_unitDirection, norm_smul_unitDirection]
  refine ⟨F, isometry_iff_dist_eq.mpr ?_, ?_, ?_⟩
  · intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hs : ‖F x - F y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      simp only [norm_sub_sq_real, hnorm, hinner]
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, hzero.trans hy.symm⟩
    obtain ⟨u, hu⟩ := hsurj (unitDirection y hy)
    let x : X := ‖y‖ • u.val
    have hxy : ‖x‖ = ‖y‖ := by
      rw [norm_smul, u.property, mul_one, Real.norm_of_nonneg (norm_nonneg y)]
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (hxy ▸ norm_ne_zero_iff.mpr hy)
    have hdir : unitDirection x hx = u := by
      apply Subtype.ext
      change (‖x‖⁻¹ : ℝ) • (‖y‖ • u.val) = u.val
      rw [hxy, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    refine ⟨x, ?_⟩
    rw [hF x hx, hxy, hdir, hu, norm_smul_unitDirection]
  · intro x
    have hx : x.val ≠ 0 := by
      intro hz
      simpa [hz] using x.property
    have hdir : unitDirection x.val hx = x := by
      apply Subtype.ext
      change (‖x.val‖⁻¹ : ℝ) • x.val = x.val
      rw [x.property, inv_one, one_smul]
    rw [hF x.val hx, hdir, x.property, one_smul]
