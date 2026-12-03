import OMAStatements.S_mo_154710

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}
  let u : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp p.1
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
      isOpen_lt continuous_snd (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
    exact h1.inter (h2.inter h3)
  have hΩ_conn : IsConnected Ω := by
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 * Real.exp (-2 * p.1))
    have hΦ_cont : Continuous Φ :=
      continuous_fst.prodMk (continuous_snd.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
    have hdom_conn : IsConnected (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
      ((convex_Ioi (0 : ℝ)).isConnected ⟨1, by norm_num⟩).prod
        ((convex_Ioo (0 : ℝ) 1).isConnected ⟨1 / 2, by norm_num⟩)
    have hΦ_im : Φ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) = Ω := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Prod.exists,
        Prod.mk.injEq, Φ, Ω, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, t, ⟨ha, ht0, ht1⟩, rfl, rfl⟩
        have hexp : 0 < Real.exp (-2 * a) := Real.exp_pos _
        refine ⟨ha, mul_pos ht0 hexp, ?_⟩
        nlinarith
      · rintro ⟨hx, hy0, hy1⟩
        have hexp : 0 < Real.exp (-2 * x) := Real.exp_pos _
        refine ⟨x, y / Real.exp (-2 * x), ⟨hx, div_pos hy0 hexp, (div_lt_one hexp).mpr hy1⟩,
          rfl, div_mul_cancel₀ y (ne_of_gt hexp)⟩
    rw [← hΦ_im]
    exact hdom_conn.image Φ hΦ_cont.continuousOn
  have hu_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
  have hdu_x : ∀ p : ℝ × ℝ, deriv (fun s : ℝ => u (s, p.2)) p.1 = p.2 * Real.exp p.1 := by
    intro p
    exact ((Real.hasDerivAt_exp p.1).const_mul p.2).deriv
  have hd2u_x : ∀ p : ℝ × ℝ, iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 = p.2 * Real.exp p.1 := by
    intro p
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun t : ℝ => u (t, p.2)) = fun t : ℝ => p.2 * Real.exp t := by
      funext t
      exact hdu_x (t, p.2)
    rw [hfun]
    exact ((Real.hasDerivAt_exp p.1).const_mul p.2).deriv
  have hd2u_y : ∀ p : ℝ × ℝ, iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2 = 0 := by
    intro p
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun t : ℝ => u (p.1, t)) = fun _ : ℝ => Real.exp p.1 := by
      funext t
      have h := (hasDerivAt_id t).mul_const (Real.exp p.1)
      rw [one_mul] at h
      exact h.deriv
    rw [hfun, deriv_const]
  have hlap_eq :
      (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2) = u := by
    funext p
    rw [hd2u_x p, hd2u_y p, add_zero]
  have hmixed_eq :
      (fun p : ℝ × ℝ => deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2) =
        fun p : ℝ × ℝ => Real.exp p.1 := by
    funext p
    have hfun : (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) =
        fun t : ℝ => t * Real.exp p.1 := by
      funext t
      exact hdu_x (p.1, t)
    rw [hfun]
    have h := (hasDerivAt_id p.2).mul_const (Real.exp p.1)
    rw [one_mul] at h
    exact h.deriv
  have hu_mem : MemLp u 2 (volume.restrict Ω) := by
    have hu_meas : AEStronglyMeasurable u (volume.restrict Ω) :=
      hu_smooth.continuous.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hu_meas]
    refine ⟨(hu_smooth.continuous.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_indicator hΩ_open.measurableSet]
    have hind_meas : Measurable (Ω.indicator (fun p : ℝ × ℝ => ‖u p ^ 2‖ₑ)) :=
      ((hu_smooth.continuous.pow 2).measurable.enorm).indicator hΩ_open.measurableSet
    have hprod_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hprod_eq, lintegral_prod _ hind_meas.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ‖u p ^ 2‖ₑ) (x, y) ∂volume ≤
          (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-4 * t))) x := by
      intro x
      by_cases hx : 0 < x
      · simp only [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
        have hpoint : ∀ y : ℝ,
            Ω.indicator (fun p : ℝ × ℝ => ‖u p ^ 2‖ₑ) (x, y) ≤
              (Set.Ioo (0 : ℝ) (Real.exp (-2 * x))).indicator
                (fun _ => ENNReal.ofReal (Real.exp (-2 * x))) y := by
          intro y
          by_cases hy : y ∈ Set.Ioo (0 : ℝ) (Real.exp (-2 * x))
          · have hmem : (x, y) ∈ Ω := ⟨hx, hy.1, hy.2⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
            rw [Real.enorm_eq_ofReal (sq_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : y * Real.exp x ≤ Real.exp (-2 * x) * Real.exp x :=
              mul_le_mul_of_nonneg_right (le_of_lt hy.2) (le_of_lt (Real.exp_pos x))
            have h2 : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
              rw [← Real.exp_add]; congr 1; ring
            have h3 : (y * Real.exp x) ^ 2 ≤ (Real.exp (-x)) ^ 2 := by
              rw [← h2]
              exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hy.1) (le_of_lt (Real.exp_pos x))) h1 2
            have h4 : (Real.exp (-x)) ^ 2 = Real.exp (-2 * x) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            linarith
          · have hnot : (x, y) ∉ Ω := by
              intro hmem
              exact hy ⟨hmem.2.1, hmem.2.2⟩
            rw [Set.indicator_of_notMem hnot]
            exact zero_le
        calc
          ∫⁻ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ‖u p ^ 2‖ₑ) (x, y) ∂volume
              ≤ ∫⁻ y : ℝ, (Set.Ioo (0 : ℝ) (Real.exp (-2 * x))).indicator
                  (fun _ => ENNReal.ofReal (Real.exp (-2 * x))) y ∂volume :=
                lintegral_mono hpoint
          _ = ENNReal.ofReal (Real.exp (-2 * x)) * volume (Set.Ioo (0 : ℝ) (Real.exp (-2 * x))) := by
                rw [lintegral_indicator measurableSet_Ioo, lintegral_const,
                  Measure.restrict_apply_univ]
          _ = ENNReal.ofReal (Real.exp (-2 * x)) * ENNReal.ofReal (Real.exp (-2 * x)) := by
                rw [Real.volume_Ioo, sub_zero]
          _ = ENNReal.ofReal (Real.exp (-4 * x)) := by
                rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
                congr 2
                ring
      · have hnot : x ∉ Set.Ioi (0 : ℝ) := hx
        rw [Set.indicator_of_notMem hnot]
        have hzero : ∀ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ‖u p ^ 2‖ₑ) (x, y) = 0 := by
          intro y
          have hmem : (x, y) ∉ Ω := fun h => hx h.1
          exact Set.indicator_of_notMem hmem _
        simp_rw [hzero]
        simp
    have hle := lintegral_mono (μ := volume) hinner
    have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-4 * t)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0
    have hfin : ∫⁻ x : ℝ, (Set.Ioi (0 : ℝ)).indicator
        (fun t => ENNReal.ofReal (Real.exp (-4 * t))) x ∂volume < ⊤ := by
      rw [lintegral_indicator measurableSet_Ioi]
      have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-4 * t)) = ‖Real.exp (-4 * t)‖ₑ := by
        intro t
        exact (Real.enorm_eq_ofReal (le_of_lt (Real.exp_pos _))).symm
      simp_rw [h1]
      exact hint_exp.2
    exact lt_of_le_of_lt hle hfin
  have hmixed_not : ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict Ω) := by
    intro hmem
    have hsq : Integrable (fun p : ℝ × ℝ => (Real.exp p.1) ^ 2) (volume.restrict Ω) :=
      hmem.integrable_sq
    have hfin : ∫⁻ p : ℝ × ℝ, ‖(Real.exp p.1) ^ 2‖ₑ ∂(volume.restrict Ω) < ⊤ := hsq.2
    rw [← lintegral_indicator hΩ_open.measurableSet] at hfin
    have hind_meas : Measurable (Ω.indicator (fun p : ℝ × ℝ => ‖(Real.exp p.1) ^ 2‖ₑ)) :=
      (((Real.continuous_exp.comp continuous_fst).pow 2).measurable.enorm).indicator
        hΩ_open.measurableSet
    have hprod_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hprod_eq, lintegral_prod _ hind_meas.aemeasurable] at hfin
    have hinner : ∀ x : ℝ,
        ∫⁻ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ‖(Real.exp p.1) ^ 2‖ₑ) (x, y) ∂volume =
          (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
      intro x
      by_cases hx : 0 < x
      · simp only [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
        have heq : ∀ y : ℝ,
            Ω.indicator (fun p : ℝ × ℝ => ‖(Real.exp p.1) ^ 2‖ₑ) (x, y) =
              (Set.Ioo (0 : ℝ) (Real.exp (-2 * x))).indicator
                (fun _ => ENNReal.ofReal ((Real.exp x) ^ 2)) y := by
          intro y
          by_cases hy : y ∈ Set.Ioo (0 : ℝ) (Real.exp (-2 * x))
          · have hmem : (x, y) ∈ Ω := ⟨hx, hy.1, hy.2⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy,
              Real.enorm_eq_ofReal (sq_nonneg _)]
          · have hnot : (x, y) ∉ Ω := fun h => hy ⟨h.2.1, h.2.2⟩
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
        simp_rw [heq]
        rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
        have hone : (Real.exp x) ^ 2 * Real.exp (-2 * x) = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          have : x + x + -2 * x = 0 := by ring
          rw [this, Real.exp_zero]
        rw [hone, ENNReal.ofReal_one]
      · have hnot : x ∉ Set.Ioi (0 : ℝ) := hx
        rw [Set.indicator_of_notMem hnot]
        have hzero : ∀ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ‖(Real.exp p.1) ^ 2‖ₑ) (x, y) = 0 := by
          intro y
          have hmem : (x, y) ∉ Ω := fun h => hx h.1
          exact Set.indicator_of_notMem hmem _
        simp_rw [hzero]
        simp
    simp_rw [hinner] at hfin
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioi] at hfin
    exact lt_irrefl ⊤ hfin
  refine ⟨Ω, u, hΩ_open, hΩ_conn, hu_smooth, hu_mem, ?_, ?_⟩
  · rw [hlap_eq]
    exact hu_mem
  · rw [hmixed_eq]
    exact hmixed_not
