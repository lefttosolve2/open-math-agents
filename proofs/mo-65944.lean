import OMAStatements.S_mo_65944

open MeasureTheory Complex Set Metric Filter
open scoped Convolution Topology

private lemma intervalIntegral_eq_sub_of_finset {f f' : ℝ → ℂ} {s : Finset ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) : ∫ t in a..b, f' t = f b - f a := by
  suffices H : ∀ n (s : Finset ℝ) (a b : ℝ), a ≤ b → (s.filter (· ∈ Ioo a b)).card ≤ n →
      ContinuousOn f (Icc a b) → (∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f (f' t) t) →
      IntervalIntegrable f' volume a b → ∫ t in a..b, f' t = f b - f a
    from H _ s a b hab le_rfl hcont hderiv hint
  intro n; induction n with
  | zero =>
    intro s a b hab hc hco hd hi
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hco (fun t ht => hd t ht (fun hs => hc hs ht)) hi
  | succ n ih =>
    intro s a b hab hc hco hd hi
    by_cases hne : (s.filter (· ∈ Ioo a b)).Nonempty
    · let m := (s.filter (· ∈ Ioo a b)).min' hne
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      have hm_u : m ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨hm.2.1.le, hm.2.2.le⟩)
      have hsub : (s.erase m).filter (· ∈ Ioo m b) ⊂ s.filter (· ∈ Ioo a b) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, Finset.min'_mem _ hne, by simp⟩
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_erase, mem_Ioo] at hx ⊢; exact ⟨hx.1.2, hm.2.1.trans hx.2.1, hx.2.2⟩
      have h_ac := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.2.1.le (hco.mono (Icc_subset_Icc_right hm.2.2.le))
        (fun t ht => hd t ⟨ht.1, ht.2.trans hm.2.2⟩ fun hts => (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hts, ht.1, ht.2.trans hm.2.2⟩)).not_gt ht.2)
        (hi.mono_set (uIcc_subset_uIcc_left hm_u))
      have h_cb := ih (s.erase m) m b hm.2.2.le (Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hc)) (hco.mono (Icc_subset_Icc_left hm.2.1.le))
        (fun t ht htm => hd t ⟨hm.2.1.trans ht.1, ht.2⟩ fun hts => htm (Finset.mem_erase.mpr ⟨ht.1.ne', hts⟩)) (hi.mono_set (uIcc_subset_uIcc_right hm_u))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set (uIcc_subset_uIcc_left hm_u)) (hi.mono_set (uIcc_subset_uIcc_right hm_u)), h_ac, h_cb]; ring
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hco (fun t ht => hd t ht (fun hs => hne hs ht)) hi

private lemma rlinear_decomp (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    (L w : ℂ) = (1 / 2 : ℂ) * ((L 1 : ℂ) - I * (L I : ℂ)) * w + (1 / 2 : ℂ) * ((L 1 : ℂ) + I * (L I : ℂ)) * starRingEnd ℂ w := by
  have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul]
  conv_lhs => rw [hw, L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private lemma prod_integrable_of_ball {a b : ℝ} {γ' : ℝ → ℂ} {h : ℂ → ℝ → ℂ} (R : ℝ)
    (hh : ContinuousOn (Function.uncurry h) (univ ×ˢ Icc a b)) (hsupp : ∀ u ∉ closedBall (0 : ℂ) R, ∀ t ∈ Icc a b, h u t = 0)
    (hγ' : IntervalIntegrable γ' volume a b) : Integrable (fun p : ℂ × ℝ => h p.1 p.2 * γ' p.2) (volume.prod (volume.restrict (Ioc a b))) := by
  obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : ℂ) R).prod isCompact_Icc).image_of_continuousOn (hh.mono (Set.prod_mono (subset_univ _) Subset.rfl)).norm).bddAbove
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℝ => h p.1 p.2) ((volume.prod volume).restrict (univ ×ˢ Ioc a b)) :=
    (hh.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hmeas
  have h_ae : ∀ᵐ p : ℂ × ℝ ∂volume.prod (volume.restrict (Ioc a b)), p ∈ (univ ×ˢ Ioc a b) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
      (ae_of_all _ fun _ => by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact ⟨mem_univ _, ht⟩)
  refine Integrable.mono' (g := fun p : ℂ × ℝ => (closedBall (0 : ℂ) R).indicator (fun _ => max C 0) p.1 * ‖γ' p.2‖)
    (((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)).mul_prod hγ'.1.norm)
    (hmeas.mul hγ'.1.aestronglyMeasurable.comp_snd) ?_
  filter_upwards [h_ae] with p hp
  by_cases hm : p.1 ∈ closedBall (0 : ℂ) R
  · simp only [indicator_of_mem hm, norm_mul]; exact mul_le_mul_of_nonneg_right (le_max_of_le_left (hC ⟨p, ⟨hm, Ioc_subset_Icc_self hp.2⟩, rfl⟩)) (norm_nonneg _)
  · simp [hsupp p.1 hm p.2 (Ioc_subset_Icc_self hp.2), indicator_of_notMem hm]

private lemma weak_dbar_eq_zero {a b : ℝ} {γ γ' : ℝ → ℂ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_closed : γ a = γ b)
    {s : Finset ℝ} (hγ_deriv : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt γ (γ' t) t)
    (hγ_int : IntervalIntegrable γ' volume a b) (hγ_area : (∫ t in a..b, starRingEnd ℂ (γ t) * γ' t) ≠ 0)
    {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_int : ∀ (c : ℂ) (r : ℝ), 0 < r → (∫ t in a..b, f (c + (r : ℂ) * γ t) * ((r : ℂ) * γ' t)) = 0)
    {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ u : ℂ, f u * ((fderiv ℝ ψ u 1 : ℂ) + I * (fderiv ℝ ψ u I : ℂ)) = 0 := by
  let A : ℂ := ∫ t in a..b, starRingEnd ℂ (γ t) * γ' t
  let L := fderiv ℝ ψ
  have hL_cont : Continuous L := hψ_cd.continuous_fderiv one_ne_zero
  have hγ_uIcc : ContinuousOn γ (uIcc a b) := (uIcc_of_le hab).symm ▸ hγ_cont
  have hγ'_zero : ∫ t in a..b, γ' t = 0 := by rw [intervalIntegral_eq_sub_of_finset hab hγ_cont hγ_deriv hγ_int, hγ_closed, sub_self]
  have hγγ'_int : IntervalIntegrable (fun t => γ t * γ' t) volume a b := hγ_int.continuousOn_mul hγ_uIcc
  have hγγ'_zero : ∫ t in a..b, γ t * γ' t = 0 := by
    have h := intervalIntegral_eq_sub_of_finset (f := fun t => γ t * γ t / 2) (f' := fun t => γ t * γ' t) hab (by fun_prop)
      (fun t ht hts => by
        have hd := ((hγ_deriv t ht hts).mul (hγ_deriv t ht hts)).div_const 2
        rwa [show (γ' t * γ t + γ t * γ' t) / 2 = γ t * γ' t by ring] at hd) hγγ'_int
    rw [h, hγ_closed, sub_self]
  have h_pt : ∀ u : ℂ, ∫ t in a..b, (L u (γ t) : ℂ) * γ' t = (A / 2) * ((L u 1 : ℂ) + I * (L u I : ℂ)) := fun u => by
    have h2 : IntervalIntegrable (fun t => (1 / 2 : ℂ) * ((L u 1 : ℂ) + I * (L u I : ℂ)) * (starRingEnd ℂ (γ t) * γ' t)) volume a b :=
      (hγ_int.continuousOn_mul (continuous_conj.comp_continuousOn hγ_uIcc)).const_mul _
    calc ∫ t in a..b, (L u (γ t) : ℂ) * γ' t
        = ∫ t in a..b, ((1 / 2 : ℂ) * ((L u 1 : ℂ) - I * (L u I : ℂ)) * (γ t * γ' t) +
            (1 / 2 : ℂ) * ((L u 1 : ℂ) + I * (L u I : ℂ)) * (starRingEnd ℂ (γ t) * γ' t)) :=
          intervalIntegral.integral_congr fun t _ => by rw [rlinear_decomp (L u) (γ t)]; ring
      _ = (A / 2) * ((L u 1 : ℂ) + I * (L u I : ℂ)) := by
          rw [intervalIntegral.integral_add (hγγ'_int.const_mul _) h2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, hγγ'_zero, mul_zero, zero_add]; ring
  obtain ⟨R₀, hR₀_sub⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hγ_cont.norm).bddAbove
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨a, left_mem_Icc.mpr hab, rfl⟩)
  have hψ_out : ∀ z, R₀ < ‖z‖ → ψ z = 0 ∧ L z = 0 := fun z hz =>
    let hnz : z ∉ tsupport ψ := fun h => hz.not_ge (by simpa [mem_closedBall_zero_iff] using hR₀_sub h)
    ⟨image_eq_zero_of_notMem_tsupport hnz, image_eq_zero_of_notMem_tsupport fun h => hnz (tsupport_fderiv_subset ℝ h)⟩
  have h_zero_r : ∀ r : ℝ, 0 < r → ∫ u : ℂ, f u * (∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) = 0 := fun r hr => by
    have hint1 := prod_integrable_of_ball (max R₀ 0 + r * M) (h := fun u t => f u * (ψ (u - (r : ℂ) * γ t) : ℂ))
      ((hf_cont.comp continuous_fst).continuousOn.mul <| Complex.continuous_ofReal.comp_continuousOn <|
        hψ_cd.continuous.comp_continuousOn <| continuousOn_fst.sub <| continuousOn_const.mul <| hγ_cont.comp continuousOn_snd fun _ h => h.2)
      (fun u hu t ht => by
        rw [mem_closedBall_zero_iff, not_le] at hu
        have h2 : ‖(r : ℂ) * γ t‖ ≤ r * M := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact mul_le_mul_of_nonneg_left (hM ⟨t, ht, rfl⟩) hr.le
        have h1 : R₀ < ‖u - (r : ℂ) * γ t‖ := by linarith [norm_le_norm_sub_add u ((r : ℂ) * γ t), le_max_left R₀ 0]
        simp [(hψ_out _ h1).1]) hγ_int
    simp_rw [intervalIntegral.integral_of_le hab, ← integral_const_mul, ← mul_assoc]; rw [integral_integral_swap hint1]
    have h_shift : ∀ t, ∫ u : ℂ, f u * (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t = ∫ c : ℂ, (ψ c : ℂ) * f (c + (r : ℂ) * γ t) * γ' t := fun t => by
      rw [← integral_add_right_eq_self (fun u : ℂ => f u * (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) ((r : ℂ) * γ t)]
      refine integral_congr_ae (ae_of_all _ fun c => ?_); simp only [add_sub_cancel_right]; ring
    simp_rw [h_shift]
    have hint2 := prod_integrable_of_ball (max R₀ 0) (h := fun c t => (ψ c : ℂ) * f (c + (r : ℂ) * γ t))
      (((Complex.continuous_ofReal.comp hψ_cd.continuous).comp continuous_fst).continuousOn.mul <|
        hf_cont.comp_continuousOn <| continuousOn_fst.add <| continuousOn_const.mul <| hγ_cont.comp continuousOn_snd fun _ h => h.2)
      (fun c hc t _ => by rw [mem_closedBall_zero_iff, not_le] at hc; simp [(hψ_out _ (lt_of_le_of_lt (le_max_left R₀ 0) hc)).1]) hγ_int
    rw [← integral_integral_swap hint2]
    refine integral_eq_zero_of_ae (ae_of_all _ fun c => ?_); dsimp only; rw [← intervalIntegral.integral_of_le hab]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    calc ∫ t in a..b, (ψ c : ℂ) * f (c + (r : ℂ) * γ t) * γ' t
        = ((ψ c : ℂ) / (r : ℂ)) * ∫ t in a..b, f (c + (r : ℂ) * γ t) * ((r : ℂ) * γ' t) := by
          rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t _ => by field_simp [hrC]
      _ = 0 := by rw [hf_int c r hr, mul_zero]
  set C₀ : ℂ := (A / 2) * ∫ u : ℂ, f u * ((L u 1 : ℂ) + I * (L u I : ℂ))
  have hC₀_zero : C₀ = 0 := by
    rw [← norm_le_zero_iff]; refine le_of_forall_pos_le_add fun ε hε => ?_
    let R₁ := max R₀ 0 + M; let Cf := max (sSup ((fun u => ‖f u‖) '' closedBall 0 R₁)) 0; let G := ∫ t in a..b, ‖γ' t‖
    let η := ε / ((volume (closedBall (0 : ℂ) R₁)).toReal * Cf * (M + 1) * max G 0 + 1); have hη : 0 < η := by positivity
    obtain ⟨δ, hδ, hLδ⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 : ℂ) (R₁ + M)).uniformContinuousOn_of_continuous hL_cont.continuousOn) η hη
    let r : ℝ := min 1 (δ / (2 * (M + 1))); have hr0 : 0 < r := lt_min one_pos (by positivity); have hr1 : r ≤ 1 := min_le_left _ _
    have hint_L : Integrable (fun u : ℂ => f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) volume :=
      (prod_integrable_of_ball R₁ (h := fun u t => f u * (L u (γ t) : ℂ))
        ((hf_cont.comp continuous_fst).continuousOn.mul <| Complex.continuous_ofReal.comp_continuousOn <|
          (hL_cont.continuousOn.comp continuousOn_fst fun _ _ => mem_univ _).clm_apply (hγ_cont.comp continuousOn_snd fun _ h => h.2))
        (fun u hu t _ => by rw [mem_closedBall_zero_iff, not_le] at hu; simp [(hψ_out _ (by linarith [le_max_left R₀ 0])).2]) hγ_int).integral_prod_left.congr
        (ae_of_all _ fun u => by simp [intervalIntegral.integral_of_le hab, ← integral_const_mul, mul_assoc])
    have hint_r : Integrable (fun u : ℂ => f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) volume :=
      (prod_integrable_of_ball R₁ (h := fun u t => f u * (ψ (u - (r : ℂ) * γ t) : ℂ))
        ((hf_cont.comp continuous_fst).continuousOn.mul <| Complex.continuous_ofReal.comp_continuousOn <|
          hψ_cd.continuous.comp_continuousOn <| continuousOn_fst.sub <| continuousOn_const.mul <| hγ_cont.comp continuousOn_snd fun _ h => h.2)
        (fun u hu t ht => by
          rw [mem_closedBall_zero_iff, not_le] at hu
          have h2 : ‖(r : ℂ) * γ t‖ ≤ M := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            nlinarith [hM ⟨t, ht, rfl⟩, norm_nonneg (γ t)]
          have h1 : R₀ < ‖u - (r : ℂ) * γ t‖ := by linarith [norm_le_norm_sub_add u ((r : ℂ) * γ t), le_max_left R₀ 0]
          simp [(hψ_out _ h1).1]) hγ_int).integral_prod_left.congr
        (ae_of_all _ fun u => by simp [intervalIntegral.integral_of_le hab, ← integral_const_mul, mul_assoc])
    have hC₀_eq : C₀ = ∫ u : ℂ, (f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) + (r : ℂ)⁻¹ * (f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) := by
      rw [integral_add hint_L (hint_r.const_mul _), integral_const_mul, h_zero_r r hr0, mul_zero, add_zero]
      dsimp [C₀]; simp_rw [h_pt, mul_left_comm (f _), integral_const_mul]
    rw [hC₀_eq]
    have h_bd : ∀ u ∈ closedBall (0 : ℂ) R₁, ‖(f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) + (r : ℂ)⁻¹ * (f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t)‖ ≤ Cf * (η * M * max G 0) := by
      intro u hu
      have hsub : ∫ t in a..b, (((ψ (u - (r : ℂ) * γ t) - ψ u) / r) : ℂ) * γ' t = (r : ℂ)⁻¹ * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t := by
        have h0 : ∫ t in a..b, (ψ u : ℂ) * γ' t = 0 := by rw [intervalIntegral.integral_const_mul, hγ'_zero, mul_zero]
        have ha : IntervalIntegrable (fun t => (r : ℂ)⁻¹ * ((ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t)) volume a b :=
          (hγ_int.continuousOn_mul (Complex.continuous_ofReal.comp_continuousOn <| hψ_cd.continuous.comp_continuousOn <| continuousOn_const.sub (continuousOn_const.mul hγ_uIcc))).const_mul _
        calc ∫ t in a..b, (((ψ (u - (r : ℂ) * γ t) - ψ u) / r) : ℂ) * γ' t
            = ∫ t in a..b, ((r : ℂ)⁻¹ * ((ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) - (r : ℂ)⁻¹ * ((ψ u : ℂ) * γ' t)) := intervalIntegral.integral_congr fun t _ => by ring
          _ = (r : ℂ)⁻¹ * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t := by rw [intervalIntegral.integral_sub ha ((hγ_int.const_mul _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, mul_zero, sub_zero]
      have h_eq : (f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) + (r : ℂ)⁻¹ * (f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) =
          f u * ∫ t in a..b, (((ψ (u - (r : ℂ) * γ t) - ψ u) / r + L u (γ t)) : ℂ) * γ' t := by
        have h1 : IntervalIntegrable (fun t => (((ψ (u - (r : ℂ) * γ t) - ψ u) / r) : ℂ) * γ' t) volume a b := by
          simpa using hγ_int.continuousOn_mul (((Complex.continuous_ofReal.comp_continuousOn (hψ_cd.continuous.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hγ_uIcc)))).sub continuousOn_const).div_const _)
        have h2 : IntervalIntegrable (fun t => (L u (γ t) : ℂ) * γ' t) volume a b := hγ_int.continuousOn_mul (Complex.continuous_ofReal.comp_continuousOn <| (L u).continuous.comp_continuousOn hγ_uIcc)
        simp_rw [add_mul]; rw [intervalIntegral.integral_add h1 h2, hsub]; ring
      rw [h_eq, norm_mul]
      have hfu : ‖f u‖ ≤ Cf := le_max_of_le_left <| le_csSup ((isCompact_closedBall (0 : ℂ) R₁).image hf_cont.norm).bddAbove ⟨u, hu, rfl⟩
      have h_ftc : ∀ t ∈ Icc a b, ‖((ψ (u - (r : ℂ) * γ t) - ψ u) / r + L u (γ t))‖ ≤ η * M := fun t ht => by
        have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ψ (u - ((s * r : ℝ) : ℂ) * γ t)) (-r * L (u - ((s * r : ℝ) : ℂ) * γ t) (γ t)) s := fun s => by
          have h1 : HasDerivAt (fun s : ℝ => u - ((s * r : ℝ) : ℂ) * γ t) ((-r) • γ t) s := by
            simpa [Complex.real_smul] using (((hasDerivAt_id s).mul_const r).ofReal_comp.mul_const (γ t)).const_sub u
          have hd := (hψ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
          dsimp [Function.comp] at hd
          rw [← Complex.real_smul (x := -r), map_smul, smul_eq_mul] at hd
          exact hd
        have hsub' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (Continuous.intervalIntegrable (by fun_prop) 0 1)
        simp only [one_mul, zero_mul, Complex.ofReal_zero, sub_zero] at hsub'
        rw [intervalIntegral.integral_const_mul] at hsub'
        have hsub'' : ∫ s in (0:ℝ)..1, L (u - ((s * r : ℝ) : ℂ) * γ t) (γ t) = -(ψ (u - (r : ℂ) * γ t) - ψ u) / r := by
          have heq : (fun s : ℝ => L (u - ((s * r : ℝ) : ℂ) * γ t) (γ t)) = (fun x : ℝ => L (u - γ t * ↑(r * x)) (γ t)) := by
            ext x; simp [mul_comm]
          rw [heq, ← hsub']; field_simp [hr0.ne']
        have h_eq_int : (ψ (u - (r : ℂ) * γ t) - ψ u) / r + L u (γ t) = ∫ s in (0:ℝ)..1, (L u (γ t) - L (u - ((s * r : ℝ) : ℂ) * γ t) (γ t)) := by
          rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1),
            intervalIntegral.integral_const, sub_zero, one_smul, hsub'']
          field_simp [hr0.ne']; ring
        rw [h_eq_int]
        have hni : ‖∫ s in (0:ℝ)..1, (L u (γ t) - L (u - ((s * r : ℝ) : ℂ) * γ t) (γ t))‖ ≤ (η * M) * |1 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          have hs01 : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs)
          have hdist : dist u (u - ((s * r : ℝ) : ℂ) * γ t) < δ := by
            rw [dist_eq_norm, sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs01.1 hr0.le)]
            calc s * r * ‖γ t‖ ≤ 1 * (δ / (2 * (M + 1))) * M := by gcongr; exact hs01.2; exact min_le_right _ _; exact hM ⟨t, ht, rfl⟩
              _ = (δ / (2 * (M + 1))) * M := by ring
              _ < δ := by have : δ * M < δ * (2 * (M + 1)) := mul_lt_mul_of_pos_left (by linarith) hδ; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
          have hmem2 : u - ((s * r : ℝ) : ℂ) * γ t ∈ closedBall (0 : ℂ) (R₁ + M) := by
            rw [mem_closedBall_zero_iff] at hu ⊢
            calc ‖u - ((s * r : ℝ) : ℂ) * γ t‖ ≤ ‖u‖ + s * r * ‖γ t‖ := by
                  simpa [norm_mul, Complex.norm_real, abs_of_nonneg hs01.1, abs_of_nonneg hr0.le] using
                    norm_sub_le u (((s * r : ℝ) : ℂ) * γ t)
              _ ≤ R₁ + 1 * 1 * M := by gcongr; exact hs01.2; exact hM ⟨t, ht, rfl⟩
              _ = R₁ + M := by ring
          exact (ContinuousLinearMap.le_opNorm (L u - L (u - ((s * r : ℝ) : ℂ) * γ t)) (γ t)).trans
            (mul_le_mul (dist_eq_norm (L u) (L (u - ((s * r : ℝ) : ℂ) * γ t)) ▸
              (hLδ u (closedBall_subset_closedBall (by linarith) hu) _ hmem2 hdist).le)
              (hM ⟨t, ht, rfl⟩) (norm_nonneg _) hη.le)
        simpa using hni
      have hint_norm : ‖∫ t in a..b, (((ψ (u - (r : ℂ) * γ t) - ψ u) / r + L u (γ t)) : ℂ) * γ' t‖ ≤ η * M * max G 0 := by
        rw [intervalIntegral.integral_of_le hab]
        calc ‖∫ t in Ioc a b, _‖ ≤ ∫ t in Ioc a b, ‖(((ψ (u - (r : ℂ) * γ t) - ψ u) / r + L u (γ t)) : ℂ) * γ' t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Ioc a b, (η * M) * ‖γ' t‖ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hγ_int.1.norm.const_mul _)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa [← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_add] using h_ftc t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
          _ = η * M * G := by rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
          _ ≤ η * M * max G 0 := by gcongr; exact le_max_left G 0
      exact mul_le_mul hfu hint_norm (norm_nonneg _) (by positivity)
    have h_out0 : ∀ u ∉ closedBall (0 : ℂ) R₁, (f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) + (r : ℂ)⁻¹ * (f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t) = 0 := fun u hu => by
      rw [mem_closedBall_zero_iff, not_le] at hu
      have hψ0 : ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t = 0 := by
        rw [intervalIntegral.integral_of_le hab]; refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have h2 : ‖(r : ℂ) * γ t‖ ≤ M := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          nlinarith [hM ⟨t, Ioc_subset_Icc_self ht, rfl⟩, norm_nonneg (γ t)]
        have h1 : R₀ < ‖u - (r : ℂ) * γ t‖ := by linarith [norm_le_norm_sub_add u ((r : ℂ) * γ t), le_max_left R₀ 0]
        simp [(hψ_out _ h1).1]
      have hL0 : R₀ < ‖u‖ := by linarith [le_max_left R₀ 0]
      simp [(hψ_out _ hL0).2, hψ0]
    have h_int_bound : ‖∫ u : ℂ, (f u * ∫ t in a..b, (L u (γ t) : ℂ) * γ' t) + (r : ℂ)⁻¹ * (f u * ∫ t in a..b, (ψ (u - (r : ℂ) * γ t) : ℂ) * γ' t)‖ ≤
        ∫ u : ℂ, (closedBall (0 : ℂ) R₁).indicator (fun _ => Cf * (η * M * max G 0)) u := by
      refine norm_integral_le_of_norm_le
        ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (isCompact_closedBall (0 : ℂ) R₁).measure_lt_top.ne))
        (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ closedBall (0 : ℂ) R₁
      · simp only [indicator_of_mem hu]; exact h_bd u hu
      · rw [indicator_of_notMem hu, h_out0 u hu, norm_zero]
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real_def] at h_int_bound
    calc ‖∫ u : ℂ, _‖ ≤ (volume (closedBall (0 : ℂ) R₁)).toReal * (Cf * (η * M * max G 0)) := h_int_bound
      _ ≤ 0 + ε := by
          rw [zero_add]; dsimp [η]; have hpos : 0 < (volume (closedBall (0 : ℂ) R₁)).toReal * Cf * (M + 1) * max G 0 + 1 := by positivity
          calc (volume (closedBall (0 : ℂ) R₁)).toReal * (Cf * (ε / _ * M * max G 0))
              = ε * (((volume (closedBall (0 : ℂ) R₁)).toReal * Cf * M * max G 0) / ((volume (closedBall (0 : ℂ) R₁)).toReal * Cf * (M + 1) * max G 0 + 1)) := by ring
            _ ≤ ε * 1 := by
                gcongr; rw [div_le_one hpos]
                have hnn : 0 ≤ (volume (closedBall (0 : ℂ) R₁)).toReal * Cf * max G 0 := by positivity
                have hle : M * ((volume (closedBall (0 : ℂ) R₁)).toReal * Cf * max G 0) ≤
                    (M + 1) * ((volume (closedBall (0 : ℂ) R₁)).toReal * Cf * max G 0) :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn
                linarith
            _ = ε := mul_one ε
  simpa [C₀, L, A] using (mul_eq_zero.mp hC₀_zero).resolve_left (div_ne_zero hγ_area two_ne_zero)

private lemma mollify_differentiable {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_dbar : ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ u : ℂ, f u * ((fderiv ℝ ψ u 1 : ℂ) + I * (fderiv ℝ ψ u I : ℂ)) = 0)
    (φ : ContDiffBump (0 : ℂ)) : Differentiable ℂ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  intro z₀
  let η := φ.normed volume
  have hη_cd : ContDiff ℝ 1 η := φ.contDiff_normed.of_le (by norm_cast)
  have h_fderiv := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip) (hf_cont.locallyIntegrable (μ := volume)) hη_cd z₀
  rw [convolution_flip] at h_fderiv
  set D := (f ⋆[((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip).precompR ℂ, volume] fderiv ℝ η) z₀
  let ψ : ℂ → ℝ := fun u => η (z₀ - u)
  have hψ_cd : ContDiff ℝ 1 ψ := hη_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z₀)
  have hψ_der : ∀ u v, fderiv ℝ η (z₀ - u) v = - fderiv ℝ ψ u v := fun u v => by
    have hd : HasFDerivAt ψ (-(fderiv ℝ η (z₀ - u))) u := by
      have hc := (hη_cd.differentiable one_ne_zero (z₀ - u)).hasFDerivAt.comp u ((hasFDerivAt_const z₀ u).sub (hasFDerivAt_id u))
      refine hc.congr_fderiv (by ext w; simp)
    rw [hd.fderiv]; simp
  have hDv : ∀ v : ℂ, D v = - ∫ u : ℂ, f u * (fderiv ℝ ψ u v : ℂ) := fun v => by
    have hce := (φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_right
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip).precompR ℂ)
      (hf_cont.locallyIntegrable (μ := volume)) (hη_cd.continuous_fderiv one_ne_zero) z₀
    dsimp [D]
    rw [convolution_def, ContinuousLinearMap.integral_apply hce]
    have hfun : (fun u : ℂ => (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip).precompR ℂ (f u) (fderiv ℝ η (z₀ - u))) v) =
        (fun u : ℂ => -(f u * (fderiv ℝ ψ u v : ℂ))) := by
      ext u; simp [hψ_der, Complex.real_smul]; ring
    rw [hfun, integral_neg]
  have hCR : D 1 + I * D I = 0 := by
    rw [hDv 1, hDv I]
    have h0 := hf_dbar ψ hψ_cd hψ_supp
    have hi : ∀ v : ℂ, Integrable (fun u => f u * (fderiv ℝ ψ u v : ℂ)) volume := fun v => by
      have hsupp_v : HasCompactSupport (fun u => f u * (fderiv ℝ ψ u v : ℂ)) := by
        refine (hψ_supp.fderiv ℝ).mono' fun u hu => ?_
        by_contra hns
        have hfd : fderiv ℝ ψ u = 0 := image_eq_zero_of_notMem_tsupport hns
        exact hu (by simp [hfd])
      exact (hf_cont.mul (Complex.continuous_ofReal.comp ((hψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const))).integrable_of_hasCompactSupport hsupp_v
    have h1 : (∫ u, f u * (fderiv ℝ ψ u 1 : ℂ)) + ∫ u, I * (f u * (fderiv ℝ ψ u I : ℂ)) =
        ∫ u, (f u * (fderiv ℝ ψ u 1 : ℂ) + I * (f u * (fderiv ℝ ψ u I : ℂ))) :=
      (integral_add (hi 1) ((hi I).const_mul I)).symm
    have hsum : (∫ u, f u * (fderiv ℝ ψ u 1 : ℂ)) + I * ∫ u, f u * (fderiv ℝ ψ u I : ℂ) = 0 := by
      rw [← integral_const_mul I, h1]
      simpa [mul_add, mul_left_comm] using h0
    calc (-∫ u : ℂ, f u * (fderiv ℝ ψ u 1 : ℂ)) + I * (-∫ u : ℂ, f u * (fderiv ℝ ψ u I : ℂ))
        = -((∫ u : ℂ, f u * (fderiv ℝ ψ u 1 : ℂ)) + I * ∫ u : ℂ, f u * (fderiv ℝ ψ u I : ℂ)) := by ring
      _ = 0 := by rw [hsum, neg_zero]
  have hDI : D I = I * D 1 := by
    have := congrArg (fun z => I * z) hCR; simp only [mul_zero, mul_add, ← mul_assoc, I_mul_I, neg_one_mul] at this; linear_combination -this
  have hDw : ∀ w : ℂ, D w = w * D 1 := fun w => by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul]
    conv_lhs => rw [hw, D.map_add, D.map_smul, D.map_smul, hDI, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp <;> ring
  let D_C : ℂ →L[ℂ] ℂ := (D 1) • ContinuousLinearMap.id ℂ ℂ
  have h_eqD : ∀ x' : ℂ, D_C (x' - z₀) = D (x' - z₀) := fun x' => by
    dsimp [D_C]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hDw (x' - z₀), mul_comm]
  have hd_C : HasFDerivAt (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) D_C z₀ := by
    rw [hasFDerivAt_iff_tendsto]; simp_rw [h_eqD]; exact hasFDerivAt_iff_tendsto.mp h_fderiv
  exact hd_C.hasDerivAt.differentiableAt

private noncomputable def moreraBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (2 * (n + 1 : ℝ)), 1 / (n + 1 : ℝ), by positivity, by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩

private noncomputable def moreraConv (f : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (moreraBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private lemma differentiable_of_weak_dbar {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_dbar : ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ u : ℂ, f u * ((fderiv ℝ ψ u 1 : ℂ) + I * (fderiv ℝ ψ u I : ℂ)) = 0) : Differentiable ℂ f := by
  have h_tend : TendstoLocallyUniformlyOn (moreraConv f) f atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp ((hK.cthickening (r := 1)).uniformContinuousOn_of_continuous hf_cont.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min one_pos hδ)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hrOut : (moreraBump n).rOut < min 1 δ := by
      dsimp [moreraBump]
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
    rw [dist_comm]; dsimp [moreraConv]
    refine ((moreraBump n).dist_normed_convolution_le hf_cont.aestronglyMeasurable fun y hy => ?_).trans_lt (half_lt_self hε)
    rw [mem_ball] at hy
    have hy1 : dist y x ≤ 1 := hy.le.trans (hrOut.le.trans (min_le_left _ _))
    have hyd : dist y x < δ := hy.trans (hrOut.trans_le (min_le_right _ _))
    exact (hfδ y (mem_cthickening_of_dist_le y x 1 K hx hy1) x (self_subset_cthickening _ hx) hyd).le
  have hdiff : ∀ᶠ n in (atTop : Filter ℕ), DifferentiableOn ℂ (moreraConv f n) univ :=
    Eventually.of_forall fun n => (mollify_differentiable hf_cont hf_dbar (moreraBump n)).differentiableOn
  exact differentiableOn_univ.mp (TendstoLocallyUniformlyOn.differentiableOn h_tend hdiff isOpen_univ)

theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  refine ⟨fun f hf_cont hf_circ => ?_, fun a b γ γ' hab hγ_cont hγ_closed ⟨s, hγ_deriv⟩ hγ_int hγ_area f hf_cont hf_int => ?_⟩
  · refine differentiable_of_weak_dbar hf_cont fun ψ hψ_cd hψ_supp => weak_dbar_eq_zero
      (γ := fun t => exp (t * I)) (γ' := fun t => exp (t * I) * I) Real.two_pi_pos.le (by fun_prop)
      (by simp [Complex.exp_two_pi_mul_I]) (s := ∅) (fun t _ _ => by simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).cexp))
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ hf_cont (fun c r hr => ?_) hψ_cd hψ_supp
    · have heq : ∀ t : ℝ, starRingEnd ℂ (exp (t * I)) * (exp (t * I) * I) = I := fun t => by rw [← Complex.exp_conj]; simp [← mul_assoc, ← Complex.exp_add]
      simp [heq, Complex.real_smul, Real.pi_ne_zero]
    · have hci := hf_circ c r hr; rw [circleIntegral] at hci; convert hci using 1
      refine intervalIntegral.integral_congr fun t _ => ?_; simp [circleMap, deriv_circleMap, smul_eq_mul]; ring
  · exact differentiable_of_weak_dbar hf_cont fun ψ hψ_cd hψ_supp => weak_dbar_eq_zero hab hγ_cont hγ_closed hγ_deriv hγ_int hγ_area hf_cont hf_int hψ_cd hψ_supp
