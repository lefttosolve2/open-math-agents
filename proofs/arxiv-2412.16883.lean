import OMAStatements.S_arxiv_2412_16883

open MeasureTheory Filter OMA.S_arxiv_2412_16883

private lemma exp_neg_sq_div_four_lip (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-(a ^ 2) / 4) - Real.exp (-(b ^ 2) / 4)| ≤ |a - b| := by
  let φ : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 4)
  let φ' : ℝ → ℝ := fun t => -(t / 2) * Real.exp (-(t ^ 2) / 4)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ici 0) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 4) (-(t / 2)) t := by
      have hp := (hasDerivAt_pow 2 t).neg.div_const (4 : ℝ)
      have hval : -((2 : ℕ) * t ^ (2 - 1)) / 4 = -(t / 2) := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      rw [← hval]
      exact hp
    have h2 : HasDerivAt φ (Real.exp (-(t ^ 2) / 4) * (-(t / 2))) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have h3 : Real.exp (-(t ^ 2) / 4) * (-(t / 2)) = φ' t := by dsimp only [φ']; ring
    rw [h3] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖φ' t‖ ≤ (1 : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    rw [Real.norm_eq_abs]
    dsimp only [φ']
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
    have hexp : t / 2 ≤ Real.exp (t ^ 2 / 4) := by
      have h1 : t ^ 2 / 4 + 1 ≤ Real.exp (t ^ 2 / 4) := Real.add_one_le_exp (t ^ 2 / 4)
      nlinarith [sq_nonneg (t - 1)]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(t ^ 2) / 4)).le
    have hcancel : Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2) / 4) = 1 := by
      rw [← Real.exp_add]
      have : t ^ 2 / 4 + -(t ^ 2) / 4 = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Ici 0) hb ha
  simpa only [φ, Real.norm_eq_abs, one_mul] using hlip

private lemma likelihood_pos {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    0 < likelihood y G w := Real.exp_pos _

private lemma likelihood_le_one {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    likelihood y G w ≤ 1 := by
  unfold likelihood
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y - G w‖])

private lemma measurable_likelihood {X : Type} [MeasurableSpace X] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) {G : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) :
    Measurable (likelihood y G) := by
  unfold likelihood
  exact Real.continuous_exp.measurable.comp
    ((((measurable_const.sub hG).norm.pow_const 2).neg).div_const 2)

private lemma integrable_likelihood {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) {G : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) :
    Integrable (likelihood y G) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_likelihood y hG).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_of_nonneg (likelihood_pos y G w).le]
  exact likelihood_le_one y G w

private lemma evidence_pos {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) {G : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) :
    0 < evidence μ y G := by
  unfold evidence
  rw [integral_pos_iff_support_of_nonneg (fun w => (likelihood_pos y G w).le)
    (integrable_likelihood μ y hG)]
  have hsupp : Function.support (likelihood y G) = Set.univ := by
    ext w
    simp [(likelihood_pos y G w).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma sqrt_likelihood_diff_le {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G H : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    |Real.sqrt (likelihood y G w) - Real.sqrt (likelihood y H w)| ≤ ‖H w - G w‖ := by
  have hsq : ∀ F : X → EuclideanSpace ℝ (Fin d),
      Real.sqrt (likelihood y F w) = Real.exp (-(‖y - F w‖ ^ 2) / 4) := by
    intro F
    unfold likelihood
    rw [← Real.exp_half]
    congr 1; ring
  rw [hsq G, hsq H]
  have h1 := exp_neg_sq_div_four_lip ‖y - G w‖ ‖y - H w‖ (norm_nonneg _) (norm_nonneg _)
  have h2 : |‖y - G w‖ - ‖y - H w‖| ≤ ‖(y - G w) - (y - H w)‖ := abs_norm_sub_norm_le _ _
  have h3 : (y - G w) - (y - H w) = H w - G w := by abel
  rw [h3] at h2
  exact h1.trans h2

private lemma likelihood_diff_le {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G H : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    |likelihood y G w - likelihood y H w| ≤ 2 * ‖H w - G w‖ := by
  have hdiff : likelihood y G w - likelihood y H w =
      (Real.sqrt (likelihood y G w) + Real.sqrt (likelihood y H w)) *
        (Real.sqrt (likelihood y G w) - Real.sqrt (likelihood y H w)) := by
    have h1 := Real.sq_sqrt (likelihood_pos y G w).le
    have h2 := Real.sq_sqrt (likelihood_pos y H w).le
    nlinarith
  rw [hdiff, abs_mul]
  have hs1 : Real.sqrt (likelihood y G w) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (likelihood_le_one y G w)
  have hs2 : Real.sqrt (likelihood y H w) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (likelihood_le_one y H w)
  have hsum : |Real.sqrt (likelihood y G w) + Real.sqrt (likelihood y H w)| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    linarith
  have h3 := sqrt_likelihood_diff_le y G H w
  have h4 : 0 ≤ |Real.sqrt (likelihood y G w) - Real.sqrt (likelihood y H w)| := abs_nonneg _
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hbound
  set ZG := evidence μ y G
  have hZG_pos : 0 < ZG := evidence_pos μ y hG
  have hL2 : ∀ ε > 0, (∫ w, ‖Gε ε w - G w‖ ^ 2 ∂μ) ≤ ε ^ 2 ∧
      (∫ w, ‖Gε ε w - G w‖ ∂μ) ≤ ε := by
    intro ε hε
    have hmeas_diff : Measurable (Gε ε - G) := (hGε ε).sub hG
    have he := hbound ε hε
    have hfin : eLpNorm (Gε ε - G) 2 μ < ⊤ := lt_of_le_of_lt he ENNReal.ofReal_lt_top
    have hmem2 : MemLp (Gε ε - G) 2 μ := ⟨hmeas_diff.aestronglyMeasurable, hfin⟩
    have hint_sq : Integrable (fun w => ‖Gε ε w - G w‖ ^ 2) μ := by
      simpa [Pi.sub_apply] using hmem2.norm.integrable_sq
    have hint_norm : Integrable (fun w => ‖Gε ε w - G w‖) μ := by
      have hmem1 : MemLp (Gε ε - G) 1 μ := hmem2.mono_exponent (by norm_num)
      simpa [Pi.sub_apply] using hmem1.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
    have hl2_enn : ∫⁻ w, ‖Gε ε w - G w‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (ε ^ 2) := by
      have heq := eLpNorm_eq_lintegral_rpow_enorm (f := Gε ε - G) (μ := μ)
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
      rw [ENNReal.toReal_ofNat] at heq
      have hpow : (∫⁻ w, ‖(Gε ε - G) w‖ₑ ^ (2 : ℝ) ∂μ) = (eLpNorm (Gε ε - G) 2 μ) ^ (2 : ℝ) := by
        rw [heq, ← ENNReal.rpow_mul]
        norm_num
      rw [show (∫⁻ w, ‖Gε ε w - G w‖ₑ ^ (2 : ℝ) ∂μ) =
          ∫⁻ w, ‖(Gε ε - G) w‖ₑ ^ (2 : ℝ) ∂μ from rfl, hpow]
      calc
        (eLpNorm (Gε ε - G) 2 μ) ^ (2 : ℝ)
            ≤ (ENNReal.ofReal ε) ^ (2 : ℝ) := ENNReal.rpow_le_rpow he (by norm_num)
        _ = ENNReal.ofReal (ε ^ (2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num)
        _ = ENNReal.ofReal (ε ^ 2) := by rw [Real.rpow_two]
    have hl2 : (∫ w, ‖Gε ε w - G w‖ ^ 2 ∂μ) ≤ ε ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => sq_nonneg _)
        hint_sq.aestronglyMeasurable]
      have hcongr : (∫⁻ w, ENNReal.ofReal (‖Gε ε w - G w‖ ^ 2) ∂μ) =
          ∫⁻ w, ‖Gε ε w - G w‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ENNReal.rpow_two]
      rw [hcongr]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl2_enn
      rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at htr
    have hl1_enn : ∫⁻ w, ‖Gε ε w - G w‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
      have h12 : eLpNorm (Gε ε - G) 1 μ ≤ eLpNorm (Gε ε - G) 2 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
          hmeas_diff.aestronglyMeasurable
      have heq1 := eLpNorm_one_eq_lintegral_enorm (f := Gε ε - G) (μ := μ)
      change ∫⁻ w, ‖(Gε ε - G) w‖ₑ ∂μ ≤ ENNReal.ofReal ε
      rw [← heq1]
      exact h12.trans he
    have hl1 : (∫ w, ‖Gε ε w - G w‖ ∂μ) ≤ ε := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => norm_nonneg _)
        hint_norm.aestronglyMeasurable]
      have hcongr : (∫⁻ w, ENNReal.ofReal ‖Gε ε w - G w‖ ∂μ) = ∫⁻ w, ‖Gε ε w - G w‖ₑ ∂μ :=
        lintegral_congr fun w => ofReal_norm_eq_enorm _
      rw [hcongr]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl1_enn
      rwa [ENNReal.toReal_ofReal hε.le] at htr
    exact ⟨hl2, hl1⟩
  have hZ_tend : Tendsto (fun ε => evidence μ y (Gε ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ZG) := by
    have hdiff_bound : ∀ ε > 0, |evidence μ y (Gε ε) - ZG| ≤ 2 * ε := by
      intro ε hε
      have h1 : evidence μ y (Gε ε) - ZG = ∫ w, (likelihood y (Gε ε) w - likelihood y G w) ∂μ := by
        unfold ZG evidence
        rw [integral_sub (integrable_likelihood μ y (hGε ε)) (integrable_likelihood μ y hG)]
      rw [h1]
      have h2 : |∫ w, (likelihood y (Gε ε) w - likelihood y G w) ∂μ| ≤
          ∫ w, |likelihood y (Gε ε) w - likelihood y G w| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun w => likelihood y (Gε ε) w - likelihood y G w)
      have hmeas_diff : Measurable (Gε ε - G) := (hGε ε).sub hG
      have hmem2 : MemLp (Gε ε - G) 2 μ :=
        ⟨hmeas_diff.aestronglyMeasurable, lt_of_le_of_lt (hbound ε hε) ENNReal.ofReal_lt_top⟩
      have hint_norm : Integrable (fun w => ‖Gε ε w - G w‖) μ := by
        have hmem1 : MemLp (Gε ε - G) 1 μ := hmem2.mono_exponent (by norm_num)
        simpa [Pi.sub_apply] using hmem1.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
      have h3 : ∫ w, |likelihood y (Gε ε) w - likelihood y G w| ∂μ ≤
          ∫ w, 2 * ‖Gε ε w - G w‖ ∂μ := by
        refine integral_mono ((integrable_likelihood μ y (hGε ε)).sub (integrable_likelihood μ y hG)).abs
          (hint_norm.const_mul 2) fun w => ?_
        rw [abs_sub_comm]
        exact likelihood_diff_le y G (Gε ε) w
      rw [integral_const_mul] at h3
      have h4 := (hL2 ε hε).2
      linarith
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))] with ε hε_pos hε_ball
    rw [Metric.mem_ball] at hε_ball
    rw [Real.dist_eq] at hε_ball ⊢
    have hε_gt : 0 < ε := Set.mem_Ioi.mp hε_pos
    simp only [sub_zero, abs_of_pos hε_gt] at hε_ball
    have hb := hdiff_bound ε hε_gt
    linarith
  let upper : ℝ → ℝ := fun ε =>
    Real.sqrt (((2 / ZG) * ε ^ 2 +
      2 * (1 / Real.sqrt ZG - 1 / Real.sqrt (evidence μ y (Gε ε))) ^ 2) / 2)
  have hupper_tend : Tendsto upper (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun ε : ℝ => (2 / ZG) * ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tendsto_const_nhds (x := 2 / ZG)).mul (hid.pow 2)
    have h2 : Tendsto (fun ε => 2 * (1 / Real.sqrt ZG - 1 / Real.sqrt (evidence μ y (Gε ε))) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsq : Tendsto (fun ε => Real.sqrt (evidence μ y (Gε ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt ZG)) :=
        (Real.continuous_sqrt.tendsto ZG).comp hZ_tend
      have hinv : Tendsto (fun ε => 1 / Real.sqrt (evidence μ y (Gε ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt ZG)) :=
        tendsto_const_nhds.div hsq (Real.sqrt_pos.mpr hZG_pos).ne'
      have hsub := (tendsto_const_nhds (x := 1 / Real.sqrt ZG)).sub hinv
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hsub.pow 2)
    have hsum : Tendsto (fun ε => ((2 / ZG) * ε ^ 2 +
        2 * (1 / Real.sqrt ZG - 1 / Real.sqrt (evidence μ y (Gε ε))) ^ 2) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (h1.add h2).div_const 2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Filter.Eventually.of_forall fun ε => Real.sqrt_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [hellinger, upper]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  set ZH := evidence μ y (Gε ε)
  have hZH_pos : 0 < ZH := evidence_pos μ y (hGε ε)
  have hmeas_diff : Measurable (Gε ε - G) := (hGε ε).sub hG
  have hmem2 : MemLp (Gε ε - G) 2 μ :=
    ⟨hmeas_diff.aestronglyMeasurable, lt_of_le_of_lt (hbound ε hε) ENNReal.ofReal_lt_top⟩
  have hint_sq : Integrable (fun w => ‖Gε ε w - G w‖ ^ 2) μ := by
    simpa [Pi.sub_apply] using hmem2.norm.integrable_sq
  have hint_lhs : Integrable (fun w => (Real.sqrt (likelihood y G w / ZG) -
      Real.sqrt (likelihood y (Gε ε) w / ZH)) ^ 2) μ := by
    have hmeas_lhs : Measurable (fun w => (Real.sqrt (likelihood y G w / ZG) -
        Real.sqrt (likelihood y (Gε ε) w / ZH)) ^ 2) :=
      (((Real.continuous_sqrt.measurable.comp ((measurable_likelihood y hG).div_const ZG)).sub
        (Real.continuous_sqrt.measurable.comp ((measurable_likelihood y (hGε ε)).div_const ZH))).pow_const 2)
    refine (integrable_const ((1 / Real.sqrt ZG + 1 / Real.sqrt ZH) ^ 2)).mono'
      hmeas_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha : Real.sqrt (likelihood y G w / ZG) ≤ 1 / Real.sqrt ZG := by
      rw [Real.sqrt_div (likelihood_pos y G w).le]
      exact div_le_div_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (likelihood_le_one y G w))
        (Real.sqrt_nonneg _)
    have hb : Real.sqrt (likelihood y (Gε ε) w / ZH) ≤ 1 / Real.sqrt ZH := by
      rw [Real.sqrt_div (likelihood_pos y (Gε ε) w).le]
      exact div_le_div_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (likelihood_le_one y (Gε ε) w))
        (Real.sqrt_nonneg _)
    have ha0 : 0 ≤ Real.sqrt (likelihood y G w / ZG) := Real.sqrt_nonneg _
    have hb0 : 0 ≤ Real.sqrt (likelihood y (Gε ε) w / ZH) := Real.sqrt_nonneg _
    nlinarith
  have hpoint : ∀ w, (Real.sqrt (likelihood y G w / ZG) - Real.sqrt (likelihood y (Gε ε) w / ZH)) ^ 2 ≤
      (2 / ZG) * ‖Gε ε w - G w‖ ^ 2 +
        2 * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH) ^ 2 := by
    intro w
    rw [Real.sqrt_div (likelihood_pos y G w).le, Real.sqrt_div (likelihood_pos y (Gε ε) w).le]
    set A := Real.sqrt (likelihood y G w)
    set B := Real.sqrt (likelihood y (Gε ε) w)
    have hsplit : A / Real.sqrt ZG - B / Real.sqrt ZH =
        (A - B) / Real.sqrt ZG + B * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH) := by ring
    rw [hsplit]
    have hcs : ((A - B) / Real.sqrt ZG + B * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH)) ^ 2 ≤
        2 * ((A - B) / Real.sqrt ZG) ^ 2 + 2 * (B * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH)) ^ 2 := by
      nlinarith [sq_nonneg ((A - B) / Real.sqrt ZG - B * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH))]
    have hAB : (A - B) ^ 2 ≤ ‖Gε ε w - G w‖ ^ 2 := by
      have h1 := sqrt_likelihood_diff_le y G (Gε ε) w
      rw [← sq_abs (A - B)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hterm1 : 2 * ((A - B) / Real.sqrt ZG) ^ 2 ≤ (2 / ZG) * ‖Gε ε w - G w‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hZG_pos.le]
      have heq : 2 * ((A - B) ^ 2 / ZG) = (2 / ZG) * (A - B) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hAB (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hZG_pos.le)
    have hB1 : B ^ 2 ≤ 1 := by
      dsimp only [B]
      rw [Real.sq_sqrt (likelihood_pos y (Gε ε) w).le]
      exact likelihood_le_one y (Gε ε) w
    have hterm2 : 2 * (B * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH)) ^ 2 ≤
        2 * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (1 / Real.sqrt ZG - 1 / Real.sqrt ZH)]
    linarith
  have hint_rhs : Integrable (fun w => (2 / ZG) * ‖Gε ε w - G w‖ ^ 2 +
      2 * (1 / Real.sqrt ZG - 1 / Real.sqrt ZH) ^ 2) μ :=
    (hint_sq.const_mul (2 / ZG)).add (integrable_const _)
  have hmono := integral_mono hint_lhs hint_rhs hpoint
  rw [integral_add (hint_sq.const_mul (2 / ZG)) (integrable_const _),
    integral_const_mul, integral_const] at hmono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hl2 := (hL2 ε hε).1
  have h2ZG_nn : 0 ≤ 2 / ZG := div_nonneg (by norm_num) hZG_pos.le
  nlinarith
