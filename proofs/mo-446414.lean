import OMAStatements.S_mo_446414
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446414.main) := by
  intro H
  set K : Set (Fin 1 → ℝ) := Set.Icc (fun _ => (1:ℝ)) (fun _ => 2) with hKdef
  have hKm : MeasurableSet K := measurableSet_Icc
  have hKvol : (volume K) = 1 := by
    rw [hKdef, Real.volume_Icc_pi]; norm_num
  have hKfin : volume K ≠ ⊤ := by rw [hKvol]; exact ENNReal.one_ne_top
  have memK : ∀ ξ ∈ K, 1 ≤ ξ 0 ∧ ξ 0 ≤ 2 := fun ξ h => ⟨h.1 0, h.2 0⟩
  have hone : MemLp (K.indicator fun _ => (1:ℂ)) 2 (volume : Measure (Fin 1 → ℝ)) :=
    memLp_indicator_const 2 hKm (1:ℂ) (Or.inr hKfin)
  have mk : ∀ g : (Fin 1 → ℝ) → ℂ, Continuous g → (∀ ξ ∈ K, ‖g ξ‖ ≤ 2) →
      MemLp (K.indicator g) 2 (volume : Measure (Fin 1 → ℝ)) := by
    intro g hg hb
    have h2 : MemLp (K.indicator fun _ => (2:ℂ)) 2 (volume : Measure (Fin 1 → ℝ)) :=
      memLp_indicator_const 2 hKm (2:ℂ) (Or.inr hKfin)
    refine h2.of_le (hg.aestronglyMeasurable.indicator hKm) (Filter.Eventually.of_forall ?_)
    intro ξ
    by_cases hξ : ξ ∈ K
    · simp only [Set.indicator_of_mem hξ]; simpa using hb ξ hξ
    · simp [Set.indicator_of_notMem hξ]
  let e : ℝ → (Fin 1 → ℝ) → ℂ := fun s ξ =>
    Complex.exp (Complex.I * ((1:ℝ):ℂ) * (s:ℂ) * ((ξ 0 : ℝ) : ℂ))
  have he : ∀ s, MemLp (K.indicator (e s)) 2 (volume : Measure (Fin 1 → ℝ)) := by
    intro s
    apply mk
    · fun_prop
    · intro ξ _
      simp only [e]
      rw [Complex.norm_exp]
      have : (Complex.I * ((1:ℝ):ℂ) * (s:ℂ) * ((ξ 0 : ℝ) : ℂ)).re = 0 := by simp
      rw [this]; norm_num
  have hvm : MemLp (K.indicator fun ξ => Complex.I * ((ξ 0 : ℝ) : ℂ)) 2
      (volume : Measure (Fin 1 → ℝ)) := by
    apply mk
    · fun_prop
    · intro ξ hξ
      have := memK ξ hξ
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (by linarith)]; exact this.2
  let φ := hone.toLp _
  let u : ℝ → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := fun s => (he s).toLp _
  let v := hvm.toLp _
  have hu : ∀ s : ℝ, ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)), u s ξ =
      Complex.exp (Complex.I * ((1:ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ)) * φ ξ := by
    intro s
    filter_upwards [(he s).coeFn_toLp, hone.coeFn_toLp] with ξ h1 h2
    simp only [u, φ] at h1 h2 ⊢
    rw [h1, h2]
    by_cases hξ : ξ ∈ K
    · simp [Set.indicator_of_mem hξ, e]
    · simp [Set.indicator_of_notMem hξ]
  have hd : HasDerivAt u v 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_
      (Asymptotics.isLittleO_pow_id (by norm_num))
    refine Asymptotics.IsBigO.of_bound 4 ?_
    have hev : ∀ᶠ h : ℝ in nhds 0, |h| ≤ 1/2 := by
      have : Metric.ball (0:ℝ) (1/2) ∈ nhds (0:ℝ) := Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [this] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh; exact hh.le
    filter_upwards [hev] with h hh
    rw [Lp.norm_def, zero_add]
    have hb : eLpNorm (⇑(u h - u 0 - h • v)) 2 (volume : Measure (Fin 1 → ℝ)) ≤
        eLpNorm (K.indicator fun _ => (4 * h ^ 2 : ℝ)) 2 (volume : Measure (Fin 1 → ℝ)) := by
      apply eLpNorm_mono_ae_real
      filter_upwards [Lp.coeFn_sub (u h - u 0) (h • v), Lp.coeFn_sub (u h) (u 0),
        Lp.coeFn_smul h v, (he h).coeFn_toLp, (he 0).coeFn_toLp, hvm.coeFn_toLp]
        with ξ h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply]
      simp only [u, v] at h4 h5 h6 ⊢
      rw [h4, h5, h6]
      by_cases hξ : ξ ∈ K
      · simp only [Set.indicator_of_mem hξ, e]
        have hm := memK ξ hξ
        have key := Complex.norm_exp_sub_one_sub_id_le
          (x := Complex.I * ((1:ℝ):ℂ) * (h:ℂ) * ((ξ 0 : ℝ) : ℂ)) ?_
        · have hn : ‖Complex.I * ((1:ℝ):ℂ) * (h:ℂ) * ((ξ 0 : ℝ) : ℂ)‖ = |h| * ξ 0 := by
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_nonneg (show (0:ℝ) ≤ ξ 0 by linarith)]; norm_num
          rw [hn] at key
          have e0 : Complex.exp (Complex.I * ((1:ℝ):ℂ) * ((0:ℝ):ℂ) * ((ξ 0 : ℝ) : ℂ)) = 1 := by
            simp
          rw [e0]
          have : Complex.exp (Complex.I * ((1:ℝ):ℂ) * (h:ℂ) * ((ξ 0 : ℝ) : ℂ)) - 1 -
              h • (Complex.I * ((ξ 0 : ℝ) : ℂ)) = Complex.exp (Complex.I * ((1:ℝ):ℂ) * (h:ℂ)
              * ((ξ 0 : ℝ) : ℂ)) - 1 - Complex.I * ((1:ℝ):ℂ) * (h:ℂ) * ((ξ 0 : ℝ) : ℂ) := by
            rw [Complex.real_smul]; push_cast; ring
          rw [this]
          refine key.trans ?_
          have : (|h| * ξ 0) ^ 2 = h ^ 2 * ξ 0 ^ 2 := by rw [mul_pow, sq_abs]
          rw [this]
          have : ξ 0 ^ 2 ≤ 4 := by nlinarith
          nlinarith [sq_nonneg h]
        · have hn : ‖Complex.I * ((1:ℝ):ℂ) * (h:ℂ) * ((ξ 0 : ℝ) : ℂ)‖ = |h| * ξ 0 := by
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_nonneg (show (0:ℝ) ≤ ξ 0 by linarith)]; norm_num
          rw [hn]; nlinarith [abs_nonneg h]
      · simp [Set.indicator_of_notMem hξ]
    rw [eLpNorm_indicator_const hKm (by norm_num) (by norm_num), hKvol] at hb
    simp only [ENNReal.one_rpow, mul_one] at hb
    have hb' : eLpNorm (⇑(u h - u 0 - h • v)) 2 (volume : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal (4 * h ^ 2) := by
      refine hb.trans (le_of_eq ?_)
      rw [Real.enorm_eq_ofReal (by positivity)]
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hb'
    refine this.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc := H 1 0 1 φ u v hu hd
  have hz : volume K = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hc, hvm.coeFn_toLp, hone.coeFn_toLp] with ξ h1 h2 h3 hξ
    simp only [v, φ] at h1 h2 h3
    rw [h2, h3] at h1
    simp only [Set.indicator_of_mem hξ] at h1
    have hm := memK ξ hξ
    have : (2:ℂ) * (Complex.I * ((ξ 0 : ℝ) : ℂ)) = 0 := by
      push_cast at h1 ⊢; linear_combination h1
    simp at this
    linarith
  rw [hKvol] at hz; exact one_ne_zero hz
