import OMAStatements.S_mo_254834

-- Problem: mo-254834 (statement written in this run, statements/mo-254834.lean)
-- Credit: @julianibarz

open MeasureTheory Set
open scoped ENNReal

namespace Mo254834

noncomputable def phase (t s : ℝ) : ℝ :=
  t ^ 2 * (t - s) ^ 2 / ((t - s) ^ 2 + (t ^ 2) ^ 2)

lemma phase_smooth :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => phase p.1 p.2) {p : ℝ × ℝ | p.1 ≠ p.2} := by
  unfold phase
  apply ContDiffOn.div (by fun_prop) (by fun_prop)
  intro p hp
  have hd : 0 < (p.1 - p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  positivity

lemma phase_diag (t : ℝ) : phase t t = 0 := by simp [phase]

lemma phase_nonneg (t s : ℝ) : 0 ≤ phase t s := by unfold phase; positivity

lemma phase_le_sq (t s : ℝ) : phase t s ≤ t ^ 2 := by
  by_cases h : t = s
  · subst s
    simpa only [phase_diag] using sq_nonneg t
  unfold phase
  have hd : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  apply (div_le_iff₀ (by positivity)).2
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (t ^ 2))) (sq_nonneg t)

lemma phase_le_dist (t s : ℝ) : phase t s ≤ |t - s| := by
  by_cases h : t = s
  · subst s
    simp [phase_diag]
  unfold phase
  have hd : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  rw [← sq_abs (t - s)]
  apply (div_le_iff₀ (by rw [sq_abs]; positivity)).2
  have ha : t ^ 2 * |t - s| ≤ |t - s| ^ 2 + (t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (t ^ 2 - |t - s|), sq_nonneg (t ^ 2), sq_nonneg |t - s|]
  calc
    _ = |t - s| * (t ^ 2 * |t - s|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma phase_ge_half_sq {t s : ℝ} (ht : 0 < t) (h : t ^ 2 ≤ |t - s|) :
    t ^ 2 / 2 ≤ phase t s := by
  unfold phase
  have ht2 : 0 < t ^ 2 := by positivity
  have hs : (t ^ 2) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs (t - s)]
    exact pow_le_pow_left₀ ht2.le h 2
  apply (le_div_iff₀ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_left hs ht2.le
  linarith only [hm]

noncomputable def kernel (lam t s : ℝ) : ℝ := Real.sin (lam * phase t s) / |t - s|

lemma kernel_integrable (lam t u : ℝ) :
    IntegrableOn (kernel lam t) (Icc 0 u) := by
  have hmeas : Measurable (kernel lam t) := by
    unfold kernel phase
    fun_prop
  apply Integrable.of_bound hmeas.aestronglyMeasurable |lam|
  filter_upwards with s
  by_cases h : t = s
  · subst s
    simp [kernel]
  have hd : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [Real.norm_eq_abs, kernel, abs_div, abs_of_nonneg hd.le]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ |lam * phase t s| := Real.abs_sin_le_abs
    _ = |lam| * phase t s := by rw [abs_mul, abs_of_nonneg (phase_nonneg t s)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (phase_le_dist t s) (abs_nonneg lam)

lemma scaled_phase_bounds {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a (2 * a)) (s : ℝ) :
    0 ≤ (1 / (4 * a ^ 2)) * phase t s ∧ (1 / (4 * a ^ 2)) * phase t s ≤ 1 := by
  have hd : 0 < 4 * a ^ 2 := by positivity
  refine ⟨mul_nonneg (by positivity) (phase_nonneg t s), ?_⟩
  rw [one_div, inv_mul_le_iff₀ hd, mul_one]
  calc
    phase t s ≤ t ^ 2 := phase_le_sq t s
    _ ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 2
    _ = 4 * a ^ 2 := by ring

lemma sin_eighth_pos : 0 < Real.sin (1 / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

-- On this interval, the phase is comparable to t squared and the sine is positive.
lemma integral_kernel_lower {a t : ℝ} (ha : 0 < a) (ha' : a < 1 / 8)
    (ht : t ∈ Icc a (2 * a)) :
    Real.sin (1 / 8) * Real.log (a / (4 * a ^ 2)) ≤
      ∫ s in Icc 0 (3 * a), kernel (1 / (4 * a ^ 2)) t s := by
  let lam : ℝ := 1 / (4 * a ^ 2)
  have ht0 : 0 < t := ha.trans_le ht.1
  have hd : 0 < 4 * a ^ 2 := by positivity
  have hab : t + 4 * a ^ 2 ≤ t + a := by
    have := mul_le_mul_of_nonneg_right (show 4 * a ≤ 1 by linarith) ha.le
    nlinarith only [this]
  have hsub : Icc (t + 4 * a ^ 2) (t + a) ⊆ Icc 0 (3 * a) :=
    Icc_subset_Icc (by linarith) (by linarith [ht.2])
  have hki : IntegrableOn (kernel lam t) (Icc 0 (3 * a)) := kernel_integrable lam t _
  have hkn (s : ℝ) : 0 ≤ kernel lam t s := by
    have h := scaled_phase_bounds ha ht s
    exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (by linarith [Real.pi_gt_three])))
      (abs_nonneg _)
  have hcont : ContinuousOn (fun s : ℝ => Real.sin (1 / 8) * (s - t)⁻¹)
      (Icc (t + 4 * a ^ 2) (t + a)) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s hs
    exact ne_of_gt (by linarith [hs.1])
  calc
    _ = ∫ s in Icc (t + 4 * a ^ 2) (t + a), Real.sin (1 / 8) * (s - t)⁻¹ := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_comp_sub_right]
      rw [show t + 4 * a ^ 2 - t = 4 * a ^ 2 by ring, show t + a - t = a by ring,
        integral_inv_of_pos hd ha]
    _ ≤ ∫ s in Icc (t + 4 * a ^ 2) (t + a), kernel lam t s := by
      apply setIntegral_mono_on (hcont.integrableOn_compact isCompact_Icc)
        (hki.mono_set hsub) measurableSet_Icc
      intro s hs
      have hst : t < s := by linarith [hs.1]
      have hdist : |t - s| = s - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
      have htsq : t ^ 2 ≤ 4 * a ^ 2 := by
        calc
          t ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
          _ = 4 * a ^ 2 := by ring
      have hbig : t ^ 2 ≤ |t - s| := by rw [hdist]; linarith [hs.1]
      have hasq : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le ht.1 2
      have harg : (1 : ℝ) / 8 ≤ lam * phase t s := by
        dsimp [lam]
        simp only [one_div, le_inv_mul_iff₀ hd]
        linarith [phase_ge_half_sq ht0 hbig]
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ 1 / 8 by linarith [Real.pi_gt_three])
        (show lam * phase t s ≤ Real.pi / 2 from
          (scaled_phase_bounds ha ht s).2.trans (by linarith [Real.pi_gt_three])) harg
      rw [kernel, hdist, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hsin (by positivity)
    _ ≤ _ := setIntegral_mono_set hki (Filter.Eventually.of_forall hkn) hsub.eventuallyLE

noncomputable def pulse (a : ℝ) : ℝ → ℂ :=
  (Icc 0 (3 * a)).indicator (fun _ => 1)

lemma pulse_memLp (a : ℝ) : MemLp (pulse a) 2 (volume.restrict (Icc 0 1)) :=
  (memLp_const (1 : ℂ)).indicator measurableSet_Icc

lemma pulse_lintegral {a : ℝ} (ha : a < 1 / 8) :
    ∫⁻ s in Icc (0 : ℝ) 1, ‖pulse a s‖ₑ ^ 2 = ENNReal.ofReal (3 * a) := by
  have hsub : Icc (0 : ℝ) (3 * a) ⊆ Icc 0 1 :=
    Icc_subset_Icc le_rfl (by linarith)
  have heq (s : ℝ) :
      ‖pulse a s‖ₑ ^ 2 = (Icc 0 (3 * a)).indicator (fun _ => (1 : ℝ≥0∞)) s := by
    by_cases hs : s ∈ Icc 0 (3 * a) <;> simp [pulse, hs]
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
    setLIntegral_const, one_mul, Real.volume_Icc, sub_zero]

lemma pulse_action {a : ℝ} (ha : a < 1 / 8) (lam t : ℝ) :
    ∫ s in Icc (0 : ℝ) 1, (kernel lam t s : ℂ) * pulse a s =
      Complex.ofReal (∫ s in Icc 0 (3 * a), kernel lam t s) := by
  have hsub : Icc (0 : ℝ) (3 * a) ⊆ Icc 0 1 :=
    Icc_subset_Icc le_rfl (by linarith)
  have heq (s : ℝ) : (kernel lam t s : ℂ) * pulse a s =
      (Icc 0 (3 * a)).indicator (fun s => (kernel lam t s : ℂ)) s := by
    by_cases hs : s ∈ Icc 0 (3 * a) <;> simp [pulse, hs]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
    integral_complex_ofReal]

lemma exists_scale (M K : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 / 8 ∧ M ≤ 1 / (4 * a ^ 2) ∧
      K < Real.log (a / (4 * a ^ 2)) := by
  let B : ℝ := |M| + 1
  have hB : 0 < B := by positivity
  obtain ⟨a, hapos, halt⟩ := exists_between (show
      0 < min (1 / 8 : ℝ) (min (1 / (4 * B)) (Real.exp (-K) / 4)) by positivity)
  have ha : a < 1 / 8 := halt.trans_le (min_le_left _ _)
  have haB : a < 1 / (4 * B) :=
    halt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haK : a < Real.exp (-K) / 4 :=
    halt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, hapos, ha, (le_div_iff₀ (by positivity)).2 ?_, ?_⟩
  · have hMB : M ≤ B := by dsimp [B]; linarith [le_abs_self M]
    have haa : a ^ 2 ≤ a := by
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) hapos.le).trans_eq (mul_one a)
    calc
      M * (4 * a ^ 2) ≤ B * (4 * a ^ 2) := mul_le_mul_of_nonneg_right hMB (by positivity)
      _ ≤ B * (4 * a) := mul_le_mul_of_nonneg_left (by linarith only [haa]) hB.le
      _ ≤ 1 := by nlinarith only [(lt_div_iff₀ (show 0 < 4 * B by positivity)).1 haB]
  · have hlt : 4 * a < Real.exp (-K) := by linarith only [haK]
    have hlog : Real.log (4 * a) < -K := by
      simpa only [Real.log_exp] using Real.log_lt_log (by positivity) hlt
    have hratio : a / (4 * a ^ 2) = (4 * a)⁻¹ := by field_simp
    rw [hratio, Real.log_inv]
    linarith only [hlog]

end Mo254834

open Mo254834

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254834.main) := by
  intro h
  obtain ⟨C, lam0, hbound⟩ := h phase phase_smooth phase_diag
    (fun t s => ⟨phase_nonneg t s, phase_le_dist t s⟩)
  let D : ℝ := 2 * |C| + 1
  have hD : 0 ≤ D := by positivity
  obtain ⟨a, ha, ha', hlam, hlog⟩ := exists_scale lam0 (D / Real.sin (1 / 8))
  let lam : ℝ := 1 / (4 * a ^ 2)
  have htest := hbound lam hlam (pulse a) (pulse_memLp a)
  change (∫⁻ t in Icc (0 : ℝ) 1,
      ‖∫ s in Icc (0 : ℝ) 1, (kernel lam t s : ℂ) * pulse a s‖ₑ ^ 2) ≤
    ENNReal.ofReal (C ^ 2) * (∫⁻ s in Icc (0 : ℝ) 1, ‖pulse a s‖ₑ ^ 2) at htest
  rw [pulse_lintegral ha'] at htest
  have hsub : Icc a (2 * a) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ha.le (by linarith)
  have hlarge : D ≤ Real.sin (1 / 8) * Real.log (a / (4 * a ^ 2)) := by
    rw [mul_comm, ← div_le_iff₀ sin_eighth_pos]
    exact hlog.le
  have hpoint (t : ℝ) (ht : t ∈ Icc a (2 * a)) :
      ENNReal.ofReal (D ^ 2) ≤
        ‖∫ s in Icc (0 : ℝ) 1, (kernel lam t s : ℂ) * pulse a s‖ₑ ^ 2 := by
    have hlow : D ≤ ∫ s in Icc 0 (3 * a), kernel lam t s :=
      hlarge.trans (integral_kernel_lower ha ha' ht)
    have hnonneg := hD.trans hlow
    rw [pulse_action ha', ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg, ← ENNReal.ofReal_pow hnonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hD hlow 2)
  have hsq : ENNReal.ofReal (D ^ 2) * ENNReal.ofReal a ≤
      ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (3 * a) := by
    calc
      _ = ∫⁻ _ in Icc a (2 * a), ENNReal.ofReal (D ^ 2) := by
        rw [setLIntegral_const, Real.volume_Icc, show 2 * a - a = a by ring]
      _ ≤ ∫⁻ t in Icc a (2 * a),
          ‖∫ s in Icc (0 : ℝ) 1, (kernel lam t s : ℂ) * pulse a s‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_Icc hpoint
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
          ‖∫ s in Icc (0 : ℝ) 1, (kernel lam t s : ℂ) * pulse a s‖ₑ ^ 2 :=
        lintegral_mono_set hsub
      _ ≤ _ := htest
  rw [← ENNReal.ofReal_mul (sq_nonneg D), ← ENNReal.ofReal_mul (sq_nonneg C)] at hsq
  have hre := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsq
  have hDC : D ^ 2 ≤ 3 * C ^ 2 := (mul_le_mul_iff_of_pos_right ha).1 (by
    nlinarith only [hre])
  dsimp [D] at hDC
  nlinarith only [hDC, sq_abs C, abs_nonneg C, sq_nonneg C]
