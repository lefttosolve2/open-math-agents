import OMAStatements.S_mo_391609

open OMA.S_mo_391609 Set Metric

noncomputable def psiF (A B t : ℝ) : ℝ := t ^ (-A) * (1 - t) ^ (-B)

noncomputable def phiF (A B s : ℝ) : ℝ := ∫ t in s..1, psiF A B t

lemma psiF_pos (A B t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < psiF A B t := by
  obtain ⟨h0, h1⟩ := ht
  unfold psiF
  have : 0 < 1 - t := by linarith
  positivity

lemma psiF_cd (A B : ℝ) : ContDiffOn ℝ 1 (psiF A B) (Ioo 0 1) := by
  unfold psiF
  apply ContDiffOn.mul
  · exact ContDiffOn.rpow_const_of_ne contDiffOn_id (fun x hx => ne_of_gt hx.1)
  · apply ContDiffOn.rpow_const_of_ne (contDiffOn_const.sub contDiffOn_id)
    intro x hx
    have := hx.2
    simp only [id]
    linarith

lemma psiF_hasDeriv (A B t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (psiF A B) (psiF A B t * (-A / t + B / (1 - t))) t := by
  obtain ⟨h0, h1⟩ := ht
  have h1t : 0 < 1 - t := by linarith
  have e1 : HasDerivAt (fun x : ℝ => x ^ (-A)) (-A * t ^ (-A - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have e2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (-B)) (-B * (1 - t) ^ (-B - 1) * (-1)) t := by
    have := Real.hasDerivAt_rpow_const (x := 1 - t) (p := -B) (Or.inl h1t.ne')
    have h3 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact this.comp t h3
  refine HasDerivAt.congr_deriv (f := psiF A B) (e1.mul e2) ?_
  rw [Real.rpow_sub h0, Real.rpow_sub h1t, Real.rpow_one, Real.rpow_one]
  unfold psiF
  field_simp

lemma psiF_int (A B : ℝ) (hB : B < 1) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    IntervalIntegrable (psiF A B) MeasureTheory.volume a 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-B)) MeasureTheory.volume 0 (1 - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_left 1
  have h3 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-B)) MeasureTheory.volume 1 a := by
    simpa using h2
  have h4 := h3.symm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha1] at h4 ⊢
  have hne : ∀ x ∈ Icc a 1, x ≠ 0 := fun x hx => by
    have := hx.1
    linarith
  have hc : ContinuousOn (fun t : ℝ => t ^ (-A)) (Icc a 1) :=
    ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hne x hx))
  have := h4.mul_continuousOn hc isCompact_Icc
  refine this.congr_fun (fun x _ => ?_) measurableSet_Icc
  simp only [psiF]
  ring

lemma phiF_hasDeriv (A B : ℝ) (hB : B < 1) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (phiF A B) (-psiF A B s) s := by
  have hci : IsOpen (Ioo (0:ℝ) 1) := isOpen_Ioo
  have hco : ContinuousOn (psiF A B) (Ioo 0 1) := (psiF_cd A B).continuousOn
  have := intervalIntegral.integral_hasDerivAt_left (f := psiF A B) (a := s) (b := 1)
    (psiF_int A B hB s hs.1 hs.2.le)
    (hco.stronglyMeasurableAtFilter hci s hs)
    (hco.continuousAt (hci.mem_nhds hs))
  exact this

lemma phiF_cd (A B : ℝ) (hB : B < 1) : ContDiffOn ℝ 2 (phiF A B) (Ioo 0 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (phiF_hasDeriv A B hB x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have : ContDiffOn ℝ 1 (fun x => -psiF A B x) (Ioo 0 1) := (psiF_cd A B).neg
  refine this.congr (fun x hx => ?_)
  exact (phiF_hasDeriv A B hB x hx).deriv

lemma norm_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (u : ℝ) :
    ‖x + u • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * u * x i + u ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
    PiLp.norm_single]
  simp only [norm_one, mul_one, Real.norm_eq_abs, conj_trivial, sq_abs]
  ring

lemma line_hasDeriv {d : ℕ} (A B : ℝ) (hB : B < 1) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hy : ‖y‖ ^ 2 ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u : ℝ => phiF A B (‖y + u • EuclideanSpace.single i (1 : ℝ)‖ ^ 2))
      (-psiF A B (‖y‖ ^ 2) * (2 * y i)) 0 := by
  have hq : HasDerivAt (fun u : ℝ => ‖y‖ ^ 2 + 2 * u * y i + u ^ 2) (2 * y i) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).mul_const (y i)).const_add (‖y‖ ^ 2)).add
      (hasDerivAt_pow 2 (0:ℝ))
    exact h.congr_deriv (by simp)
  have hp := phiF_hasDeriv A B hB (‖y‖ ^ 2 + 2 * 0 * y i + 0 ^ 2) (by simpa using hy)
  have := hp.comp (0:ℝ) hq
  simp only [norm_line]
  exact this.congr_deriv (by simp)

lemma pd_eq {d : ℕ} (A B : ℝ) (hB : B < 1) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hy : ‖y‖ ^ 2 ∈ Ioo (0:ℝ) 1) :
    pd (fun x => phiF A B (‖x‖ ^ 2)) i y = -psiF A B (‖y‖ ^ 2) * (2 * y i) :=
  (line_hasDeriv A B hB y i hy).deriv

lemma pd_second {d : ℕ} (A B : ℝ) (hB : B < 1) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hx : ‖x‖ ^ 2 ∈ Ioo (0:ℝ) 1) :
    deriv (fun t : ℝ => pd (fun x => phiF A B (‖x‖ ^ 2)) i
        (x + t • EuclideanSpace.single i (1 : ℝ))) 0
      = -(psiF A B (‖x‖ ^ 2) * (-A / ‖x‖ ^ 2 + B / (1 - ‖x‖ ^ 2)) * (2 * x i) * (2 * x i))
        - psiF A B (‖x‖ ^ 2) * 2 := by
  set q := ‖x‖ ^ 2 with hqdef
  set Q : ℝ → ℝ := fun t => q + 2 * t * x i + t ^ 2 with hQ
  have hQd : HasDerivAt Q (2 * x i) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).mul_const (x i)).const_add q).add
      (hasDerivAt_pow 2 (0:ℝ))
    exact h.congr_deriv (by simp)
  have hQ0 : Q 0 = q := by simp [hQ]
  have hQc : ContinuousAt Q 0 := hQd.continuousAt
  have hev : ∀ᶠ t in nhds (0:ℝ), Q t ∈ Ioo (0:ℝ) 1 := by
    apply hQc.eventually
    rw [hQ0]
    exact isOpen_Ioo.mem_nhds hx
  have hcong : (fun t : ℝ => pd (fun x => phiF A B (‖x‖ ^ 2)) i
        (x + t • EuclideanSpace.single i (1 : ℝ)))
      =ᶠ[nhds 0] fun t : ℝ => -psiF A B (Q t) * (2 * (x i + t)) := by
    filter_upwards [hev] with t ht
    have ht' : ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ∈ Ioo (0:ℝ) 1 := by
      rw [norm_line]; exact ht
    rw [pd_eq A B hB _ i ht', norm_line]
    have hxi : (x + t • EuclideanSpace.single i (1 : ℝ)) i = x i + t := by simp
    rw [hxi]
  rw [hcong.deriv_eq]
  have hpsi := psiF_hasDeriv A B (Q 0) (by rw [hQ0]; exact hx)
  have hc := hpsi.comp (0:ℝ) hQd
  have h3 : HasDerivAt (fun t : ℝ => 2 * (x i + t)) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add (x i)).const_mul 2
  have := (hc.neg).mul h3
  refine this.deriv.trans ?_
  simp only [Function.comp_apply, Pi.neg_apply, hQ0, add_zero]
  ring

lemma alg_id (d c P q : ℝ) (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    (1 - q) * (-(P * (-(d / 2) / q + (c / 2) / (1 - q)) * 4 * q) - P * 2 * d)
      - c * (-(P * 2 * q)) = 0 := by
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_391609.main := by
  intro d c hd hc0 hc2 z hz r hr0 hr1
  set A : ℝ := (d : ℝ) / 2 with hA
  set B : ℝ := c / 2 with hBdef
  have hB1 : B < 1 := by rw [hBdef]; linarith
  have hmem : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ ball z r, ‖x‖ ^ 2 ∈ Ioo (0:ℝ) 1 := by
    rintro x ⟨hx0, hxz⟩
    rw [mem_ball_zero_iff] at hx0
    rw [mem_ball, dist_eq_norm] at hxz
    have h1 : 1 - r < ‖x‖ := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith
    have h0 : 0 ≤ ‖x‖ := norm_nonneg _
    constructor <;> nlinarith
  refine ⟨fun x => phiF A B (‖x‖ ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (phiF A B) (Icc ((1 - r) ^ 2) 1) := by
      have hle : (1 - r) ^ 2 ≤ 1 := by nlinarith
      have hpos : 0 < (1 - r) ^ 2 := by
        have : 0 < 1 - r := by linarith
        positivity
      have hint : MeasureTheory.IntegrableOn (psiF A B) (uIcc ((1 - r) ^ 2) 1) := by
        rw [uIcc_of_le hle]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 (psiF_int A B hB1 _ hpos hle)
      have := intervalIntegral.continuousOn_primitive_interval_left (μ := MeasureTheory.volume) hint
      rwa [uIcc_of_le hle] at this
    refine hcont.comp (continuous_norm.pow 2).continuousOn (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_closedBall_zero_iff] at hx1
    rw [mem_ball, dist_eq_norm] at hx2
    have h1 : 1 - r < ‖x‖ := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith
    have h0 : 0 < 1 - r := by linarith
    constructor
    · nlinarith
    · nlinarith [norm_nonneg x]
  · intro x hx _
    simp [phiF, hx]
  · exact (phiF_cd A B hB1).comp ((contDiff_norm_sq ℝ).contDiffOn) hmem
  · intro x hx
    have hq := hmem x hx
    have hsq : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    have hlap : lap (fun x : EuclideanSpace ℝ (Fin d) => phiF A B (‖x‖ ^ 2)) x
        = -(psiF A B (‖x‖ ^ 2) * (-A / ‖x‖ ^ 2 + B / (1 - ‖x‖ ^ 2)) * 4 * ‖x‖ ^ 2)
          - psiF A B (‖x‖ ^ 2) * 2 * d := by
      have h2 : ∀ i : Fin d, deriv (fun t : ℝ => pd (fun x : EuclideanSpace ℝ (Fin d) => phiF A B (‖x‖ ^ 2)) i
          (x + t • EuclideanSpace.single i (1 : ℝ))) 0
          = -(psiF A B (‖x‖ ^ 2) * (-A / ‖x‖ ^ 2 + B / (1 - ‖x‖ ^ 2)) * 4) * (x i) ^ 2
            - psiF A B (‖x‖ ^ 2) * 2 := fun i => by
        rw [pd_second A B hB1 x i hq]; ring
      unfold lap
      rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hgrad : ∑ i, x i * pd (fun x : EuclideanSpace ℝ (Fin d) => phiF A B (‖x‖ ^ 2)) i x
        = -(psiF A B (‖x‖ ^ 2) * 2 * ‖x‖ ^ 2) := by
      have h3 : ∀ i : Fin d, x i * pd (fun x : EuclideanSpace ℝ (Fin d) => phiF A B (‖x‖ ^ 2)) i x
          = -(psiF A B (‖x‖ ^ 2) * 2) * (x i) ^ 2 := fun i => by
        rw [pd_eq A B hB1 x i hq]; ring
      rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.mul_sum, hsq]
      ring
    rw [hlap, hgrad]
    have hq0 : ‖x‖ ^ 2 ≠ 0 := hq.1.ne'
    have hq1 : 1 - ‖x‖ ^ 2 ≠ 0 := by have := hq.2; linarith
    exact alg_id (d : ℝ) c _ _ hq0 hq1
  · intro x hx
    have hq := hmem x hx
    have hlt : 0 < phiF A B (‖x‖ ^ 2) := by
      unfold phiF
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · exact psiF_int A B hB1 _ hq.1 hq.2.le
      · exact fun t ht => psiF_pos A B t ⟨hq.1.trans ht.1, ht.2⟩
      · exact hq.2
    exact hlt
