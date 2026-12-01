import OMAStatements.S_mo_379101

private lemma mass {s : ℝ} (hs : 1 ≤ s) : (∫ x in (1:ℝ)..s, (x^2)⁻¹) ≤ 1 := by
  have h0 : (0:ℝ) ∉ Set.uIcc 1 s := by simp [Set.uIcc_of_le hs]
  have h := integral_zpow (a := (1:ℝ)) (b := s) (n := (-2:ℤ)) (Or.inr ⟨by norm_num, h0⟩)
  norm_num at h
  rw [h]
  have : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
  linarith

private lemma kern {a s t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 1 ≤ t) (ht' : t ≤ s) : (a + Real.exp (-(s-t))) * (a + Real.exp (-t)) ≤ 3 * (a + Real.exp (-s)) := by
  have h1 : Real.exp (-(s-t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq : Real.exp (-(s-t)) * Real.exp (-t) = Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
  nlinarith [mul_nonneg ha (sub_nonneg.mpr ha'), mul_nonneg ha (sub_nonneg.mpr h1), mul_nonneg ha (sub_nonneg.mpr h2), Real.exp_pos (-s)]

theorem OMA.solution : type_of% @OMA.S_mo_379101.main := by
  intro C hC
  refine ⟨2*C, by positivity, ?_⟩
  intro α hα hα' Y hY hYn H T hT
  let w := fun t : ℝ => α^2 + Real.exp (-t)
  have wp (t : ℝ) : 0 < w t := by dsimp [w]; positivity
  let F := fun t : ℝ => Y t * t^2 / w t
  have cf : ContinuousOn F (Set.Icc 1 T) := by
    apply ContinuousOn.div₀
    · exact (hY.mono Set.Icc_subset_Ici_self).mul (continuousOn_id.pow 2)
    · dsimp [w]; fun_prop
    · exact fun t _ => (wp t).ne'
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) cf
  let M := F s
  have hs1 := hs.1
  have Ms : 0 ≤ M := div_nonneg (mul_nonneg (hYn s hs1) (sq_nonneg _)) (wp s).le
  have eqM : M * w s = Y s * s^2 := div_mul_cancel₀ _ (wp s).ne'
  have upper (x : ℝ) (hx : x ∈ Set.Icc 1 T) : Y x * x^2 ≤ M * w x :=
    (div_le_iff₀ (wp x)).mp (isMaxOn_iff.mp hmax x hx)
  let K := fun t : ℝ => α^2 + Real.exp (-(s-t))
  have hi : (∫ t in (1:ℝ)..s, K t * Y t) ≤ 3*M*w s := by
    calc
      _ ≤ ∫ t in (1:ℝ)..s, (3*M*w s)*(t^2)⁻¹ := by
        apply intervalIntegral.integral_mono_on hs1
        · apply ContinuousOn.intervalIntegrable_of_Icc hs1
          apply ContinuousOn.mul _ (hY.mono Set.Icc_subset_Ici_self)
          dsimp [K]; fun_prop
        · apply ContinuousOn.intervalIntegrable_of_Icc hs1
          apply continuousOn_const.mul
          apply (continuousOn_id.pow 2).inv₀
          intro x hx
          exact pow_ne_zero _ (by linarith [hx.1] : x ≠ 0)
        · intro x hx
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity [show 0 < x by linarith [hx.1]] : 0 < x^2)]
          have k0 : 0 ≤ K x := by dsimp [K]; positivity
          have hk : K x * w x ≤ 3*w s := kern (sq_nonneg _) (by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]) hx.1 hx.2
          have hu := mul_le_mul_of_nonneg_left (upper x ⟨hx.1, hx.2.trans hs.2⟩) k0
          nlinarith [mul_le_mul_of_nonneg_left hk Ms]
      _ = (3*M*w s)*(∫ t in (1:ℝ)..s, (t^2)⁻¹) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (mass hs1) (show 0 ≤ 3*M*w s by positivity [wp s])
  have hh := H s hs1
  change Y s - 1 / (100 * s^2) * (∫ t in (1:ℝ)..s, K t * Y t) ≤ C * (w s / s^2) * Y 1 at hh
  have sp : 0 < s := by linarith
  field_simp [sp.ne'] at hh
  have hb : M ≤ 2*C*Y 1 := by
    apply (le_of_mul_le_mul_right _ (wp s))
    nlinarith [mul_nonneg (mul_nonneg hC.le (hYn 1 le_rfl)) (wp s).le]
  have ht0 : 0 < T := by linarith
  have hhT := (upper T ⟨hT,le_rfl⟩).trans (mul_le_mul_of_nonneg_right hb (wp T).le)
  change Y T ≤ 2*C*(w T / T^2)*Y 1
  field_simp [ht0.ne']
  linarith only [hhT]
