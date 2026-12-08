import OMAStatements.S_mo_182841

-- Problem: Capacity approximations by sets with regular boundary (is continuity sufficient?)
-- Disproof: f(p) = max 0 (1 - |p 1| - dist(p 0, [0,1])), a = 1 gives the segment [0,1] × {0},
-- which has positive logarithmic capacity (the uniform measure has finite energy), while every
-- set with Lipschitz border inside a segment is empty, hence has capacity 0.

namespace OMA.P_mo_182841

open MeasureTheory Set Filter Topology OMA.S_mo_182841
open scoped ENNReal

noncomputable def emb (t : ℝ) : Plane := EuclideanSpace.single 0 t

lemma emb_isometry : Isometry emb := by
  refine Isometry.of_dist_eq fun s t => ?_
  exact PiLp.dist_single_same 2 (fun _ => ℝ) 0 s t

lemma emb_me : MeasurableEmbedding emb :=
  emb_isometry.isClosedEmbedding.measurableEmbedding

noncomputable def μ0 : Measure Plane := (volume.restrict (Icc (0:ℝ) 1)).map emb

noncomputable def G (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (-Real.log u)

lemma G_eq_indicator : G = (Icc (-1:ℝ) 1).indicator G := by
  funext u
  by_cases hu : u ∈ Icc (-1:ℝ) 1
  · simp [hu]
  · rw [indicator_of_notMem hu]
    unfold G
    rw [ENNReal.ofReal_eq_zero, neg_nonpos]
    rw [← Real.log_abs]
    apply Real.log_nonneg
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma G_lt_top : ∫⁻ u, G u < ∞ := by
  rw [G_eq_indicator, lintegral_indicator measurableSet_Icc]
  have h1 : IntegrableOn Real.log (Icc (-1:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp intervalIntegral.intervalIntegrable_log'
  exact h1.neg.lintegral_lt_top

lemma inner_le (s : ℝ) :
    ∫⁻ t in Icc (0:ℝ) 1, kernelPos (emb s) (emb t) ≤ ∫⁻ u, G u := by
  calc ∫⁻ t in Icc (0:ℝ) 1, kernelPos (emb s) (emb t)
      ≤ ∫⁻ t, kernelPos (emb s) (emb t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, G (s - t) := by
        apply lintegral_congr_ae
        have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s := by
          exact Measure.ae_ne volume s
        filter_upwards [this] with t ht
        have hne : emb s ≠ emb t := fun h => ht (emb_isometry.injective h).symm
        simp only [kernelPos, hne, if_false, G]
        rw [emb_isometry.dist_eq, Real.dist_eq, Real.log_abs]
    _ = ∫⁻ u, G u := lintegral_sub_left_eq_self G s

lemma energyPos_lt_top : ∫⁻ x, ∫⁻ y, kernelPos x y ∂μ0 ∂μ0 < ∞ := by
  unfold μ0
  rw [emb_me.lintegral_map]
  simp_rw [emb_me.lintegral_map]
  calc ∫⁻ s in Icc (0:ℝ) 1, ∫⁻ t in Icc (0:ℝ) 1, kernelPos (emb s) (emb t)
      ≤ ∫⁻ s in Icc (0:ℝ) 1, ∫⁻ u, G u := lintegral_mono fun s => inner_le s
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top G_lt_top (by simp)


noncomputable def Kseg : Set Plane := emb '' Icc (0:ℝ) 1

lemma Kseg_compact : IsCompact Kseg := isCompact_Icc.image emb_isometry.continuous

lemma μ0_univ : μ0 univ = 1 := by
  unfold μ0
  rw [emb_me.map_apply]; simp

lemma μ0_compl : μ0 Ksegᶜ = 0 := by
  unfold μ0
  rw [emb_me.map_apply, Measure.restrict_apply' measurableSet_Icc]
  convert measure_empty (μ := (volume : Measure ℝ))
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
  intro h ht
  exact h (mem_image_of_mem _ ht)

lemma capCompact_Kseg_pos : capCompact Kseg ≠ 0 := by
  unfold capCompact
  rw [Ne, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff]
  apply ne_of_lt
  calc robinConst Kseg ≤ logEnergy μ0 := by
        unfold robinConst
        exact iInf₂_le_of_le μ0 μ0_univ (iInf_le_of_le μ0_compl le_rfl)
    _ ≤ ((∫⁻ x, ∫⁻ y, kernelPos x y ∂μ0 ∂μ0 : ℝ≥0∞) : EReal) := by
        unfold logEnergy
        calc _ ≤ ((∫⁻ x, ∫⁻ y, kernelPos x y ∂μ0 ∂μ0 : ℝ≥0∞) : EReal) - 0 :=
              EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
          _ = _ := sub_zero _
    _ < ⊤ := by
        rw [lt_top_iff_ne_top, Ne, EReal.coe_ennreal_eq_top_iff]
        exact energyPos_lt_top.ne

lemma capCompact_empty : capCompact ∅ = 0 := by
  unfold capCompact robinConst
  have : (⨅ (μ : Measure Plane) (_ : μ univ = 1) (_ : μ (∅ : Set Plane)ᶜ = 0), logEnergy μ) = ⊤ := by
    simp only [compl_empty, iInf_eq_top]
    intro μ h1 h0
    rw [h1] at h0; exact absurd h0 one_ne_zero
  rw [this]; simp

lemma innerCap_empty : innerCap ∅ = 0 := by
  unfold innerCap
  simp only [subset_empty_iff, ENNReal.iSup_eq_zero]
  intro K _ hK
  subst hK; exact capCompact_empty


noncomputable def fC (p : Plane) : ℝ := max 0 (1 - |p 1| - max 0 (max (-p 0) (p 0 - 1)))

lemma fC_cont : Continuous fC := by
  unfold fC; fun_prop

lemma fC_nonneg (p : Plane) : 0 ≤ fC p := le_max_left _ _

lemma fC_supp : HasCompactSupport fC := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 3) fun x hx => ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  unfold fC
  apply max_eq_left
  by_contra h
  push Not at h
  have h1 := le_max_left 0 (max (-x 0) (x 0 - 1))
  have h2 := le_max_left (-x 0) (x 0 - 1)
  have h3 := le_max_right (-x 0) (x 0 - 1)
  have h4 := le_max_right 0 (max (-x 0) (x 0 - 1))
  have h5 := abs_nonneg (x 1)
  have ha : |x 1| < 1 := by linarith
  have hb : -1 < x 0 := by linarith
  have hc : x 0 < 2 := by linarith
  have hn : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have : (x 1) ^ 2 < 1 := by
    have := abs_lt.mp ha; nlinarith
  have : (x 0) ^ 2 < 4 := by nlinarith
  nlinarith [norm_nonneg x]

lemma fC_level (p : Plane) (hp : p ∈ fC ⁻¹' Ici 1) : p 1 = 0 := by
  simp only [mem_preimage, mem_Ici, fC] at hp
  have h1 := le_max_left 0 (max (-p 0) (p 0 - 1))
  rcases le_max_iff.mp hp with h | h
  · norm_num at h
  · have := abs_nonneg (p 1)
    exact abs_eq_zero.mp (by linarith)

lemma emb0 (t : ℝ) : emb t 0 = t := by simp [emb]
lemma emb1 (t : ℝ) : emb t 1 = 0 := by simp [emb]

lemma Kseg_sub : Kseg ⊆ fC ⁻¹' Ici 1 := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨h0, h1⟩ := ht
  simp only [mem_preimage, mem_Ici, fC, emb0, emb1, abs_zero, sub_zero]
  rw [max_eq_left (show max (-t) (t - 1) ≤ 0 by apply max_le <;> linarith)]
  simp

lemma e1_apply (c : ℝ) (i : Fin 2) :
    (EuclideanSpace.single (1 : Fin 2) c : Plane) i = if i = 1 then c else 0 := by
  simp [PiLp.single_apply]

lemma no_interior (A : Set Plane) (hA : ∀ q ∈ A, q 1 = 0) : interior A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  set w : Plane := q + EuclideanSpace.single 1 (ε / 2)
  have hw : w ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  have h1 := hA w (interior_subset (hball hw))
  have h2 := hA q (interior_subset hq)
  simp only [w, PiLp.add_apply, e1_apply, if_true] at h1
  linarith

lemma lip_empty (A : Set Plane) (hA : ∀ q ∈ A, q 1 = 0) (hL : LipschitzBorder A) : A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hint := no_interior A hA
  have hfr : p ∈ frontier A := by
    rw [frontier, hint, sdiff_empty]; exact subset_closure hp
  obtain ⟨R, r, g, L, hr, -, hI, hF⟩ := hL p hfr
  have hpF : p ∈ Metric.ball p r ∩ frontier A := ⟨Metric.mem_ball_self hr, hfr⟩
  rw [hF] at hpF
  have hpg : R p 1 = g (R p 0) := hpF.2
  set w : Plane := R.symm (R p - EuclideanSpace.single 1 (r / 2))
  have hRw : R w = R p - EuclideanSpace.single 1 (r / 2) := by simp [w]
  have hw : w ∈ Metric.ball p r ∩ {q | R q 1 < g (R q 0)} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, ← R.dist_map, hRw, dist_eq_norm]
      simp only [sub_sub_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]; linarith
    · show R w 1 < g (R w 0)
      rw [hRw, PiLp.sub_apply, PiLp.sub_apply, e1_apply, e1_apply]
      norm_num
      linarith
  rw [← hI, hint, inter_empty] at hw
  exact hw

theorem not_main : ¬ (∀ f : Plane → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ a : ℝ, 0 < a →
        ∃ S : ℕ → Set Plane,
          (∀ n, S n ⊆ f ⁻¹' Ici a) ∧ (∀ n, LipschitzBorder (S n)) ∧
          (∀ n, Capacitable (S n)) ∧
          Tendsto (fun n => innerCap (S n)) atTop (𝓝 (innerCap (f ⁻¹' Ici a)))) := by
  intro h
  obtain ⟨S, hS, hL, -, hT⟩ := h fC fC_cont fC_supp fC_nonneg 1 one_pos
  have hSe : ∀ n, S n = ∅ := fun n =>
    lip_empty (S n) (fun q hq => fC_level q (hS n hq)) (hL n)
  simp only [hSe, innerCap_empty] at hT
  have h0 : innerCap (fC ⁻¹' Ici 1) = 0 := tendsto_nhds_unique hT tendsto_const_nhds
  have hpos : capCompact Kseg ≤ innerCap (fC ⁻¹' Ici 1) := by
    unfold innerCap
    exact le_iSup₂_of_le Kseg Kseg_compact (le_iSup_of_le Kseg_sub le_rfl)
  rw [h0, nonpos_iff_eq_zero] at hpos
  exact capCompact_Kseg_pos hpos

end OMA.P_mo_182841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182841.main) := OMA.P_mo_182841.not_main
