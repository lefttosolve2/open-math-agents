import OMAStatements.S_arxiv_2010_02981

open MeasureTheory Set
open scoped ENNReal BigOperators Pointwise
open OMA.S_arxiv_2010_02981

private lemma lintegral_gamma_eq (s : ℝ) (hs : 0 < s) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _)

private lemma lintegral_gaussian_euclidean (d : ℕ) :
    ∫⁻ p : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-‖p‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have h1 : ∫⁻ p : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-‖p‖ ^ 2)) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (- ∑ i : Fin d, (x i) ^ 2)) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
    congr 1; funext p
    congr 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1]
  have hprod : (fun x : Fin d → ℝ => ENNReal.ofReal (Real.exp (- ∑ i : Fin d, (x i) ^ 2))) =
      fun x => ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(x i) ^ 2)) := by
    funext x
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    intro i _
    exact (Real.exp_pos _).le
  rw [hprod]
  have h2 : ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(x i) ^ 2)) =
      ∏ i : Fin d, ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-t ^ 2)) := by
    have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t ^ 2))) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable.ennreal_ofReal
    clear hmp h1 hprod
    induction d with
    | zero =>
      have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      rw [MeasureTheory.volume_pi, h1, Measure.pi_pi]
      simp
    | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp' : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hEq : ∫⁻ x : Fin (k + 1) → ℝ, ∏ i : Fin (k + 1), ENNReal.ofReal (Real.exp (-(x i) ^ 2)) =
          ∫⁻ y : ℝ × (Fin k → ℝ),
            ENNReal.ofReal (Real.exp (-y.1 ^ 2)) * ∏ i : Fin k, ENNReal.ofReal (Real.exp (-(y.2 i) ^ 2)) := by
        rw [Measure.volume_eq_prod, ← hmp'.lintegral_comp_emb e.measurableEmbedding]
        congr 1; funext x
        rw [Fin.prod_univ_succ]
        rfl
      have hmul := MeasureTheory.lintegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin k → ℝ)))
        (f := fun t : ℝ => ENNReal.ofReal (Real.exp (-t ^ 2)))
        (g := fun z : Fin k → ℝ => ∏ i : Fin k, ENNReal.ofReal (Real.exp (-(z i) ^ 2)))
        hmeas.aemeasurable
        (Finset.measurable_prod _ fun i _ => hmeas.comp (measurable_pi_apply i)).aemeasurable
      rw [hEq, Measure.volume_eq_prod, hmul, ih, Fin.prod_univ_succ]
  rw [h2]
  have h1d : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-t ^ 2)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hint : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [← hg, ← ofReal_integral_eq_lintegral_ofReal (by simpa using hint)]
    exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

private lemma lintegral_comp_smul_euclidean {d : ℕ} {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : EuclideanSpace ℝ (Fin d), f p =
      ENNReal.ofReal (c ^ d) * ∫⁻ q : EuclideanSpace ℝ (Fin d), f (c • q) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal (|c| ^ d)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = c⁻¹ • s := by
      ext x
      change c • x ∈ s ↔ x ∈ c⁻¹ • s
      constructor
      · intro h; exact ⟨c • x, h, inv_smul_smul₀ hc.ne' x⟩
      · rintro ⟨y, hy, rfl⟩; rwa [smul_inv_smul₀ hc.ne']
    rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    simp [abs_inv, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr hc.ne') d)]
  have hcomp : ∫⁻ q : EuclideanSpace ℝ (Fin d), f (c • q) =
      ENNReal.ofReal (c ^ d)⁻¹ * ∫⁻ p : EuclideanSpace ℝ (Fin d), f p := by
    have := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hf e.measurable
    rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos hc] at this
    exact this.symm
  rw [hcomp, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le d),
    mul_inv_cancel₀ (pow_pos hc d).ne', ENNReal.ofReal_one, one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  let E := EuclideanSpace ℝ (Fin d)
  let g : ℝ → E → ℝ≥0∞ := fun t p =>
    ENNReal.ofReal (Real.exp (-t) * if ‖p‖ ^ 2 < t then (t - ‖p‖ ^ 2) ^ γ else 0)
  have hg_meas : Measurable (Function.uncurry g) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.mul
    · exact Real.continuous_exp.measurable.comp (measurable_fst.neg)
    · refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt ((continuous_norm.pow 2).measurable.comp measurable_snd) measurable_fst
      · exact (measurable_fst.sub ((continuous_norm.pow 2).measurable.comp measurable_snd)).pow_const γ
  have hswap : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E, g t p = ∫⁻ p : E, ∫⁻ t in Ioi (0 : ℝ), g t p :=
    MeasureTheory.lintegral_lintegral_swap hg_meas.aemeasurable
  let I : ℝ≥0∞ := ∫⁻ q : E, ENNReal.ofReal (negativeMoment γ (‖q‖ ^ 2))
  have hlhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E, g t p =
      ENNReal.ofReal (Real.Gamma (γ + (d : ℝ) / 2 + 1)) * I := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ p : E, g t p =
        ENNReal.ofReal (Real.exp (-t) * t ^ (γ + (d : ℝ) / 2)) * I := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hgt_meas : Measurable (g t) := hg_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_comp_smul_euclidean hsq_pos (g t) hgt_meas]
      have hpt : ∀ q : E, g t (Real.sqrt t • q) =
          ENNReal.ofReal (Real.exp (-t) * t ^ γ) * ENNReal.ofReal (negativeMoment γ (‖q‖ ^ 2)) := by
        intro q
        simp only [g, negativeMoment]
        rw [norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_pow, Real.sq_sqrt ht_pos.le]
        by_cases hq : ‖q‖ ^ 2 < 1
        · have hqt : t * ‖q‖ ^ 2 < t := by nlinarith
          rw [if_pos hqt, if_pos hq]
          have hsub : t - t * ‖q‖ ^ 2 = t * (1 - ‖q‖ ^ 2) := by ring
          rw [hsub, Real.mul_rpow ht_pos.le (by linarith)]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _))]
          congr 1; ring
        · have hqt : ¬ (t * ‖q‖ ^ 2 < t) := by nlinarith
          rw [if_neg hqt, if_neg hq]
          simp
      simp_rw [hpt]
      rw [lintegral_const_mul _ (by
        apply Measurable.ennreal_ofReal
        refine Measurable.ite ?_ ?_ measurable_const
        · exact measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
        · exact (measurable_const.sub (continuous_norm.pow 2).measurable).pow_const γ)]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hsq_pos.le d)]
      congr 2
      have hsqd : Real.sqrt t ^ d = t ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        ring_nf
      rw [hsqd, mul_comm (t ^ ((d : ℝ) / 2)), mul_assoc, ← Real.rpow_add ht_pos]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    rw [lintegral_mul_const _ (by
      exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (measurable_id.pow_const _)).ennreal_ofReal)]
    congr 1
    have hpos : 0 < γ + (d : ℝ) / 2 + 1 := by positivity
    simpa [add_sub_cancel_right] using lintegral_gamma_eq (γ + (d : ℝ) / 2 + 1) hpos
  have hrhs : ∫⁻ p : E, ∫⁻ t in Ioi (0 : ℝ), g t p =
      ENNReal.ofReal (Real.Gamma (γ + 1) * Real.pi ^ ((d : ℝ) / 2)) := by
    have hinner : ∀ p : E, ∫⁻ t in Ioi (0 : ℝ), g t p =
        ENNReal.ofReal (Real.Gamma (γ + 1)) * ENNReal.ofReal (Real.exp (-‖p‖ ^ 2)) := by
      intro p
      have hsub : ∫⁻ t in Ioi (0 : ℝ), g t p =
          ∫⁻ t in Ioi (‖p‖ ^ 2), ENNReal.ofReal (Real.exp (-t) * (t - ‖p‖ ^ 2) ^ γ) := by
        have hIoi : Ioi (‖p‖ ^ 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (sq_nonneg _)
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        congr 1; funext t
        by_cases ht : ‖p‖ ^ 2 < t
        · have ht0 : 0 < t := lt_of_le_of_lt (sq_nonneg _) ht
          simp [Set.indicator, ht, ht0, g]
        · simp [Set.indicator, ht, g]
      rw [hsub]
      have hshift : ∫⁻ t in Ioi (‖p‖ ^ 2), ENNReal.ofReal (Real.exp (-t) * (t - ‖p‖ ^ 2) ^ γ) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(u + ‖p‖ ^ 2)) * u ^ γ) := by
        have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun t : ℝ => (Ioi (‖p‖ ^ 2)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * (t - ‖p‖ ^ 2) ^ γ)) t)
          (‖p‖ ^ 2)
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← h1]
        congr 1; funext u
        by_cases hu : 0 < u
        · have hu' : ‖p‖ ^ 2 < u + ‖p‖ ^ 2 := by linarith
          simp [Set.indicator, hu, hu', add_sub_cancel_right]
        · have hu' : ¬ (‖p‖ ^ 2 < u + ‖p‖ ^ 2) := by linarith
          simp [Set.indicator, hu, hu']
      rw [hshift]
      have hfac' : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(u + ‖p‖ ^ 2)) * u ^ γ) =
          ENNReal.ofReal (Real.exp (-u) * u ^ γ) * ENNReal.ofReal (Real.exp (-‖p‖ ^ 2)) := by
        intro u hu
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _))]
        congr 1
        rw [neg_add, Real.exp_add]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfac']
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hpos : 0 < γ + 1 := by positivity
      simpa [add_sub_cancel_right] using lintegral_gamma_eq (γ + 1) hpos
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_gaussian_euclidean d]
    rw [← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by positivity)).le]
  have heq : ENNReal.ofReal (Real.Gamma (γ + (d : ℝ) / 2 + 1)) * I =
      ENNReal.ofReal (Real.Gamma (γ + 1) * Real.pi ^ ((d : ℝ) / 2)) := by
    rw [← hlhs, hswap, hrhs]
  have hG_pos : 0 < Real.Gamma (γ + (d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hI_eq : I = ENNReal.ofReal (Real.Gamma (γ + 1) * Real.pi ^ ((d : ℝ) / 2) /
      Real.Gamma (γ + (d : ℝ) / 2 + 1)) := by
    have h1 := congr_arg (fun z => (ENNReal.ofReal (Real.Gamma (γ + (d : ℝ) / 2 + 1)))⁻¹ * z) heq
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hG_pos).ne' ENNReal.ofReal_ne_top,
      one_mul] at h1
    rw [h1, ← ENNReal.ofReal_inv_of_pos hG_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG_pos.le)]
    congr 1; ring
  have hneg_nonneg : ∀ p : E, 0 ≤ negativeMoment γ (‖p‖ ^ 2) := by
    intro p; unfold negativeMoment
    split_ifs with h
    · exact Real.rpow_nonneg (by linarith) _
    · exact le_rfl
  have hneg_meas : Measurable (fun p : E => negativeMoment γ (‖p‖ ^ 2)) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    · exact (measurable_const.sub (continuous_norm.pow 2).measurable).pow_const γ
  have hneg_int : Integrable (fun p : E => negativeMoment γ (‖p‖ ^ 2)) volume := by
    refine ⟨hneg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : ∀ p : E, ‖negativeMoment γ (‖p‖ ^ 2)‖ₑ = ENNReal.ofReal (negativeMoment γ (‖p‖ ^ 2)) := by
      intro p
      rw [Real.enorm_eq_ofReal (hneg_nonneg p)]
    simp_rw [this]
    change I < ⊤
    rw [hI_eq]
    exact ENNReal.ofReal_lt_top
  have hint_eq : ∫ p : E, negativeMoment γ (‖p‖ ^ 2) =
      Real.Gamma (γ + 1) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (γ + (d : ℝ) / 2 + 1) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hneg_int (Filter.Eventually.of_forall hneg_nonneg)
    change ENNReal.ofReal (∫ p : E, negativeMoment γ (‖p‖ ^ 2)) = I at h1
    rw [hI_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hneg_nonneg) (by positivity)).mp h1
  rw [hint_eq]
  have hpi : Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
  rw [mul_pow, hpi]
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hG_ne : Real.Gamma (γ + (d : ℝ) / 2 + 1) ≠ 0 := hG_pos.ne'
  field_simp
