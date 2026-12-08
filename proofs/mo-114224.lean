import OMAStatements.S_mo_114224

open scoped InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_114224

private theorem risk_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E) (a : ℝ) : risk X Y a =
    (1 - a)^2 * ‖X‖^2 + 2 * a * (1 - a) * ⟪X, Y⟫_ℝ + a^2 * ‖Y‖^2 := by
  unfold risk
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem centering {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, ‖X i - mean X n‖^2 =
      (∑ i ∈ Finset.range n, ‖X i‖^2) - n * ‖mean X n‖^2 := by
  have hs : ∑ i ∈ Finset.range n, X i = (n : ℝ) • mean X n := by
    simp [mean, smul_smul, (Nat.cast_ne_zero.mpr hn.ne')]
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, hs, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_114224.main := by
  classical
  intro E _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    refine ⟨risk_expansion X Y, by by_cases he : X = Y <;> simp [oracle, he], ?_,
      fun he _ => by subst he; simp [risk, ← add_smul], ?_⟩
    · rintro a ⟨ha0, ha1⟩
      by_cases he : X = Y
      · subst he; simp [risk, oracle, ← add_smul]
      · have hne : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
        let u := (‖X‖^2 - ⟪X, Y⟫_ℝ) / ‖Y - X‖^2
        have hr (b : ℝ) : risk X Y b = ‖Y - X‖^2 * (b - u)^2 + (‖X‖^2 - ‖Y - X‖^2 * u^2) := by
          rw [risk_expansion]
          have hd : ‖Y - X‖^2 = ‖Y‖^2 - 2 * ⟪X, Y⟫_ℝ + ‖X‖^2 := by rw [norm_sub_sq_real, real_inner_comm]
          have hu : ‖Y - X‖^2 * u = ‖X‖^2 - ⟪X, Y⟫_ℝ := by dsimp [u]; field_simp [hne]
          linear_combination -b^2 * hd + 2 * b * hu
        rw [hr, hr, oracle, if_neg he]
        refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _
        change (max 0 (min 1 u) - u)^2 ≤ (a - u)^2
        rcases lt_or_ge u 0 with h | h
        · rw [min_eq_right (by linarith), max_eq_left h.le]; nlinarith
        · rcases le_or_gt u 1 with h' | h'
          · rw [min_eq_right h', max_eq_right h]; simp [sq_nonneg]
          · rw [min_eq_left h'.le, max_eq_right zero_le_one]; nlinarith
    · intro hc
      by_cases he : X = Y
      · subst he; rw [real_inner_self_eq_norm_sq] at hc; simp [oracle, hc]
      · have hd : ‖Y - X‖^2 = ‖X‖^2 + ‖Y‖^2 := by rw [norm_sub_sq_real, real_inner_comm, hc]; ring
        rw [oracle, if_neg he, hd, hc, sub_zero,
          min_eq_right (div_le_one_of_le₀ (by nlinarith [sq_nonneg ‖Y‖]) (by positivity)),
          max_eq_right (by positivity)]
  · intro X R n hn
    have hmean : mean (fun i ↦ X i - R) n = mean X n - R := by
      simp [mean, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ (show (n : ℝ) ≠ 0 by positivity)]
    simp [sampleVariance, hmean, sub_sub_sub_cancel_right]
  · intro X n hn ho
    have hsum : ‖∑ i ∈ Finset.range n, X i‖^2 = ∑ i ∈ Finset.range n, ‖X i‖^2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j hj hji => ho i hi j hj hji.symm) (by simp [hi]),
        real_inner_self_eq_norm_sq]
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    rw [sampleVariance, centering X n (by omega), ← hsum]
    simp only [mean, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_pow]
    field_simp
  · intro _ _ μ _ _ _ _ X Y hi hXi hYi hx hy
    have h := hi.integral_bilin hXi hYi (innerSL ℝ)
    change (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) = ⟪∫ ω, X ω ∂μ, ∫ ω, Y ω ∂μ⟫_ℝ at h
    simpa [L2.inner_def, hx, hy] using h
  · intro _ _ _ _ _ _ _ X hi hj hd hs hzero
    have measV : Measurable (fun x : E ↦ ‖x‖^2) := continuous_norm.pow 2 |>.measurable
    filter_upwards [strong_law_ae X hi hd hs, strong_law_ae (fun i ω ↦ ‖X i ω‖^2) hj
      (fun _ _ h ↦ (hd h).comp measV measV) (fun i ↦ (hs i).comp measV)] with ω hm hv
    have hRatio : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    have hC := hRatio.mul (hv.sub ((hzero ▸ hm).norm.pow 2))
    simp at hC
    refine hC.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    have hnI : 1 - (n : ℝ)⁻¹ ≠ 0 := by intro h; apply hn1; field_simp [hn0] at h; linarith
    rw [sampleVariance, centering _ n (by omega)]
    simp only [mean]; field_simp
  · intro n m a b s t r hn hm hr ha hb hst
    have hreform (k : ℕ) (x y : ℝ) (h : 0 < n k ∧ 0 < m k) :
        weight (n k) (m k) x y = x / (x + ((n k : ℝ) / m k) * y) := by
      have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
      rw [weight]; conv_rhs => rw [← div_div_div_cancel_right₀ hn0]
      congr 1; field_simp
    have hv := (ha.div (ha.add (hr.mul hb)) hst).sub
      ((tendsto_const_nhds (x := s)).div (tendsto_const_nhds.add (hr.mul tendsto_const_nhds)) hst)
    simp only [sub_self] at hv
    refine hv.congr' ?_
    filter_upwards [(hn.eventually (eventually_gt_atTop 0)).and (hm.eventually (eventually_gt_atTop 0))] with k hk
    rw [hreform k _ _ hk, hreform k _ _ hk]; rfl
