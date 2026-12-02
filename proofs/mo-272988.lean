import OMAStatements.S_mo_272988
import Mathlib

namespace OMA.W252b

open Set Filter Complex

noncomputable def φ (w : ℂ) : ℂ := w - w ^ 3 / 3

noncomputable def Q (w w0 : ℂ) : ℂ := 1 - (w ^ 2 + w * w0 + w0 ^ 2) / 3

noncomputable def H (w : ℂ) : ℂ := (1 - w) ^ (2⁻¹ : ℂ) * (1 + w) ^ (2⁻¹ : ℂ)

theorem φ_sub (w w0 : ℂ) : φ w - φ w0 = (w - w0) * Q w w0 := by
  unfold φ Q; ring

theorem φ_eq (w : ℂ) : φ w = w * Q w 0 := by
  unfold φ Q; ring

theorem Q_ne {w w0 : ℂ} (hw : ‖w‖ ≤ 1) (hw0 : ‖w0‖ < 1) : Q w w0 ≠ 0 := by
  intro h
  have h3 : w ^ 2 + w * w0 + w0 ^ 2 = 3 := by unfold Q at h; linear_combination (-3) * h
  have hn : ‖w ^ 2 + w * w0 + w0 ^ 2‖ < 3 := by
    calc ‖w ^ 2 + w * w0 + w0 ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ * ‖w0‖ + ‖w0‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) (by rw [norm_pow])
          rw [norm_pow, norm_mul]
      _ < 3 := by nlinarith [norm_nonneg w, norm_nonneg w0]
  rw [h3] at hn; norm_num at hn

theorem re_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hr : 1 ≤ z.re) : z = 1 := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  apply Complex.ext
  · simp; linarith
  · simp; nlinarith

theorem φ_inj : InjOn φ (Metric.closedBall (0 : ℂ) 1) := by
  intro w hw w' hw' h
  simp only [Metric.mem_closedBall, dist_zero_right] at hw hw'
  by_contra hne
  have hQ : Q w w' = 0 := by
    have := φ_sub w w'
    rw [h, sub_self] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hne
    · exact h1
  have h3 : w ^ 2 + w * w' + w' ^ 2 = 3 := by unfold Q at hQ; linear_combination (-3) * hQ
  have n1 : ‖w ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have n2 : ‖w * w'‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg w, norm_nonneg w']
  have n3 : ‖w' ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg w']
  have r1 := (Complex.re_le_norm (w ^ 2)).trans n1
  have r2 := (Complex.re_le_norm (w * w')).trans n2
  have r3 := (Complex.re_le_norm (w' ^ 2)).trans n3
  have hre : (w ^ 2).re + (w * w').re + (w' ^ 2).re = 3 := by
    have := congrArg Complex.re h3
    rw [Complex.add_re, Complex.add_re] at this
    rw [this]; norm_num
  have e1 := re_one n1 (by linarith)
  have e2 := re_one n2 (by linarith)
  apply hne
  linear_combination w' * e1 - w * e2

theorem H_sq (w : ℂ) : H w ^ 2 = 1 - w ^ 2 := by
  unfold H
  rw [mul_pow]
  have a := Complex.cpow_ofNat_inv_pow (1 - w) 2
  have b := Complex.cpow_ofNat_inv_pow (1 + w) 2
  rw [a, b]; ring

theorem re_nonneg_of {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (1 - w).re ∧ 0 ≤ (1 + w).re := by
  have := Complex.abs_re_le_norm w
  have := abs_le.1 (this.trans hw)
  simp; constructor <;> linarith

theorem H_cont {w : ℂ} (hw : ‖w‖ ≤ 1) : ContinuousAt H w := by
  have h := re_nonneg_of hw
  have hp : (0 : ℝ) < (2⁻¹ : ℂ).re := by norm_num
  unfold H
  apply ContinuousAt.mul
  · exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl h.1) hp).comp
      (continuous_const.sub continuous_id).continuousAt
  · exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl h.2) hp).comp
      (continuous_const.add continuous_id).continuousAt

theorem H_diff {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ H w := by
  have := Complex.abs_re_le_norm w
  have := abs_lt.1 (this.trans_lt hw)
  unfold H
  apply DifferentiableAt.mul
  · apply DifferentiableAt.cpow_const (by fun_prop)
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    simp; linarith
  · apply DifferentiableAt.cpow_const (by fun_prop)
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    simp; linarith

theorem H_zero : H 0 = 1 := by simp [H]
theorem H_one : H 1 = 0 := by simp [H]
theorem H_neg_one : H (-1) = 0 := by simp [H]

theorem φ_hasDeriv (w : ℂ) : HasDerivAt φ (1 - w ^ 2) w := by
  have := (hasDerivAt_id' w).sub ((hasDerivAt_pow 3 w).div_const 3)
  rw [show (1 - w ^ 2) = 1 - ((3 : ℕ) : ℂ) * w ^ (3 - 1) / 3 by norm_num]
  exact this


theorem lim_zero {f : ℂ → ℂ} {s : ℂ} (hs : ‖s‖ = 1)
    (hf : ContinuousWithinAt f (Metric.closedBall 0 1) s)
    (h0 : ∀ w, ‖w‖ < 1 → w ≠ 0 → f w = 0) : f s = 0 := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * s) (nhdsWithin 1 (Iio 1))
      (nhdsWithin s (Metric.closedBall 0 1)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have : Tendsto (fun r : ℝ => (r : ℂ) * s) (nhds 1) (nhds s) := by
        have hc : Continuous (fun r : ℝ => (r : ℂ) * s) := by fun_prop
        simpa using hc.tendsto 1
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, hs, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hr.1]; exact hr.2.le
  have h1 := hf.tendsto.comp ht
  have h2 : (f ∘ fun r : ℝ => (r : ℂ) * s) =ᶠ[nhdsWithin 1 (Iio 1)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    simp only [Function.comp]
    apply h0
    · simp only [norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hr.1]; exact hr.2
    · exact mul_ne_zero (by exact_mod_cast hr.1.ne') (by intro h; simp [h] at hs)
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  exact h3

end OMA.W252b

open Set Filter MeasureTheory Complex OMA.W252b in
theorem OMA.solution : type_of% @OMA.S_mo_272988.main := by
  dsimp only
  intro hall
  have hball : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) 1 ↔ ‖w‖ < 1 := by
    intro w; simp
  have hcball : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) 1 ↔ ‖w‖ ≤ 1 := by
    intro w; simp
  have hφc : ContinuousOn φ (Metric.closedBall 0 1) := by
    unfold φ; fun_prop
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    unfold φ; fun_prop
  have hbv : BoundedVariationOn (fun t : ℝ => φ (circleMap 0 1 t)) (Icc 0 (2 * Real.pi)) := by
    have hcd : ContDiff ℝ 1 (fun t : ℝ => φ (circleMap 0 1 t)) := by
      have h1 : ContDiff ℂ 1 φ := by unfold φ; fun_prop
      exact (h1.restrict_scalars ℝ).comp (contDiff_circleMap 0 1)
    obtain ⟨C, hC⟩ := hcd.contDiffOn.exists_lipschitzOnWith (s := Icc 0 (2 * Real.pi))
      (by norm_num) (convex_Icc _ _) isCompact_Icc
    have := hC.locallyBoundedVariationOn 0 (2 * Real.pi) (by simp; positivity)
      (by simp; positivity)
    simpa using this
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 1) := fun w hw =>
    (H_diff ((hball w).1 hw)).differentiableWithinAt
  have hsq : ∀ w ∈ Metric.ball (0 : ℂ) 1, H w ^ 2 = deriv φ w := by
    intro w _; rw [H_sq, (φ_hasDeriv w).deriv]
  have hrad : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      Tendsto (fun r : ℝ => H ((r : ℂ) * circleMap 0 1 t)) (nhdsWithin 1 (Iio 1))
        (nhds (H (circleMap 0 1 t))) := by
    refine ae_of_all _ (fun t => ?_)
    have hc := H_cont (w := circleMap 0 1 t) (by simp)
    have h2 : Tendsto (fun r : ℝ => (r : ℂ) * circleMap 0 1 t) (nhds 1)
        (nhds (circleMap 0 1 t)) := by
      have hc2 : Continuous (fun r : ℝ => (r : ℂ) * circleMap 0 1 t) := by fun_prop
      simpa using hc2.tendsto 1
    exact (hc.tendsto.comp h2).mono_left nhdsWithin_le_nhds
  have key := hall φ H hφc φ_inj hφd hbv hHd hsq hrad 1 (fun _ => 0)
    (∏ j : Fin 1, (Polynomial.X - Polynomial.C ((fun _ : Fin 1 => (0 : ℂ)) j)))
    (Polynomial.C 1) (fun _ => by simp) rfl
    (by rw [Polynomial.degree_C one_ne_zero]; exact WithBot.coe_lt_coe.2 Nat.zero_lt_one)
  obtain ⟨g, hgD, hgK, hz⟩ := key
  have hHK : ContinuousOn H (Metric.closedBall 0 1) := fun w hw =>
    (H_cont ((hcball w).1 hw)).continuousWithinAt
  have hQc : ∀ w0 : ℂ, Continuous (fun w => Q w w0) := by intro w0; unfold Q; fun_prop
  have hQdf : ∀ w0 w : ℂ, DifferentiableAt ℂ (fun w => Q w w0) w := by
    intro w0 w; unfold Q; fun_prop
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  set T : ℂ → ℂ := fun w => (1 + w * g w) * H w * (1 - w ^ 2) / Q w 0 with hT
  have hTc : ContinuousOn T (Metric.closedBall 0 1) := by
    refine ContinuousOn.div ?_ (hQc 0).continuousOn (fun w hw => Q_ne ((hcball w).1 hw) h00)
    exact ((continuousOn_const.add (continuousOn_id.mul hgK)).mul hHK).mul (by fun_prop)
  have hTd : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ T w := by
    intro w hw
    have hg : DifferentiableAt ℂ g w :=
      hgD.differentiableAt (Metric.isOpen_ball.mem_nhds ((hball w).2 hw))
    refine DifferentiableAt.div ?_ (hQdf 0 w) (Q_ne hw.le h00)
    exact ((differentiableAt_const _).add (differentiableAt_id.mul hg)).mul (H_diff hw)
      |>.mul (by fun_prop)
  have hT0 : T 0 = 1 := by simp [hT, H_zero, Q]
  set τ := deriv T 0 with hτ
  set R : ℂ → ℂ := fun w => 1 / (1 - w ^ 2 / 3) +
    w * (τ * (1 - w ^ 2 / 3) + w / 3) / (1 - w ^ 2 / 3) ^ 2 with hR
  have rel : ∀ w0 : ℂ, ‖w0‖ < 1 → w0 ≠ 0 → (1 + w0 * g w0) * H w0 / Q w0 0 = R w0 := by
    intro w0 hw0 hw00
    set N : ℂ → ℂ := fun w => T w / Q w w0 with hN
    have hNc : ContinuousOn N (Metric.closedBall 0 1) :=
      hTc.div (hQc w0).continuousOn (fun w hw => Q_ne ((hcball w).1 hw) hw0)
    have hNd : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ N w := fun w hw =>
      (hTd w hw).div (hQdf w0 w) (Q_ne hw.le hw0)
    have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ 0 ∧ z ≠ w0 ∧ ‖z‖ ≤ 1 := by
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      refine ⟨?_, ?_, hz1.le⟩
      · intro h; simp [h] at hz1
      · intro h; rw [h] at hz1; linarith
    have hJ := hz (φ w0) ⟨w0, (hball w0).2 hw0, rfl⟩
    dsimp only at hJ
    have hcirc : (∮ z in C(0, 1), N z / (z ^ 2 * (z - w0))) = 0 := by
      refine Eq.trans ?_ hJ.2
      unfold circleIntegral
      apply intervalIntegral.integral_congr
      intro t _
      have hd : deriv (fun s : ℝ => φ (circleMap 0 1 s)) t =
          (1 - circleMap 0 1 t ^ 2) * (circleMap 0 1 t * I) :=
        ((φ_hasDeriv _).comp t (hasDerivAt_circleMap 0 1 t)).deriv
      have hs := hsph (circleMap 0 1 t) (circleMap_mem_sphere 0 zero_le_one t)
      simp only [hd, deriv_circleMap, Fin.prod_univ_one,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero, smul_eq_mul]
      set w := circleMap 0 1 t
      have q1 := Q_ne hs.2.2 h00 (w := w)
      have q2 := Q_ne hs.2.2 hw0 (w := w)
      have hw0' : w - w0 ≠ 0 := sub_ne_zero.2 hs.2.1
      have hwne : w ≠ 0 := hs.1
      have hφ0 : φ w - φ 0 = w * Q w 0 := by rw [φ_sub]; ring
      rw [hφ0, φ_sub]
      simp only [hN, hT]
      field_simp
    have hdec : EqOn (fun z => N z / (z ^ 2 * (z - w0)))
        (fun z => (1 / w0 ^ 2) * ((z - w0)⁻¹ * N z) - (1 / w0 ^ 2) * ((z - 0)⁻¹ * N z)
          - (1 / w0) * (N 0 * (z - 0) ^ (-2 : ℤ)) - (1 / w0) * ((z - 0)⁻¹ * dslope N 0 z))
        (Metric.sphere 0 1) := by
      intro z hz
      have hs := hsph z hz
      have hz0 : z ≠ 0 := hs.1
      have hzw : z - w0 ≠ 0 := sub_ne_zero.2 hs.2.1
      simp only [dslope_of_ne _ hz0, slope_def_field, sub_zero, zpow_neg]
      field_simp
      ring
    rw [circleIntegral.integral_congr zero_le_one hdec] at hcirc
    have hDc : ContinuousOn (dslope N 0) (Metric.closedBall 0 1) :=
      (continuousOn_dslope (Metric.closedBall_mem_nhds 0 one_pos)).2 ⟨hNc, hNd 0 h00⟩
    have hsK : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall
    have hinv : ∀ c : ℂ, ‖c‖ < 1 → ContinuousOn (fun z : ℂ => (z - c)⁻¹) (Metric.sphere 0 1) := by
      intro c hc
      refine (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.2 ?_)
      intro h
      have h1 : ‖z‖ = 1 := by simpa using hz
      have h2 : z = c := h
      rw [h2] at h1; linarith
    have i1 : CircleIntegrable (fun z => (1 / w0 ^ 2) * ((z - w0)⁻¹ * N z)) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (continuousOn_const.mul ((hinv w0 hw0).mul (hNc.mono hsK)))
    have i2 : CircleIntegrable (fun z => (1 / w0 ^ 2) * ((z - 0)⁻¹ * N z)) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (continuousOn_const.mul ((hinv 0 h00).mul (hNc.mono hsK)))
    have i3 : CircleIntegrable (fun z => (1 / w0) * (N 0 * (z - 0) ^ (-2 : ℤ))) 0 1 := by
      apply ContinuousOn.circleIntegrable zero_le_one
      refine continuousOn_const.mul (continuousOn_const.mul ?_)
      exact (continuousOn_id.sub continuousOn_const).zpow₀ _
        (fun z hz => Or.inl (sub_ne_zero.2 (hsph z hz).1))
    have i4 : CircleIntegrable (fun z => (1 / w0) * ((z - 0)⁻¹ * dslope N 0 z)) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (continuousOn_const.mul ((hinv 0 h00).mul (hDc.mono hsK)))
    have s1 := circleIntegral.integral_sub ((i1.sub i2).sub i3) i4
    have s2 := circleIntegral.integral_sub (i1.sub i2) i3
    have s3 := circleIntegral.integral_sub i1 i2
    simp only [Pi.sub_apply] at s1 s2 s3
    rw [s1, s2, s3,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul] at hcirc
    have c1 : (∮ z in C(0, 1), (z - w0)⁻¹ * N z) = (2 * Real.pi * I : ℂ) * N w0 :=
      circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty
        ((hball w0).2 hw0) hNc (fun x hx => hNd x ((hball x).1 hx.1))
    have c2 : (∮ z in C(0, 1), (z - 0)⁻¹ * N z) = (2 * Real.pi * I : ℂ) * N 0 :=
      circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty
        ((hball 0).2 h00) hNc (fun x hx => hNd x ((hball x).1 hx.1))
    have c3 : (∮ z in C(0, 1), (z - 0) ^ (-2 : ℤ)) = 0 :=
      circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 1
    have c4 : (∮ z in C(0, 1), (z - 0)⁻¹ * dslope N 0 z) =
        (2 * Real.pi * I : ℂ) * dslope N 0 0 :=
      circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (countable_singleton 0)
        ((hball 0).2 h00) hDc
        (fun x hx => (differentiableAt_dslope_of_ne hx.2).2 (hNd x ((hball x).1 hx.1)))
    rw [c1, c2, c3, c4] at hcirc
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h2 : (2 * Real.pi * I : ℂ) * (N w0 - N 0 - w0 * dslope N 0 0) = 0 := by
      have := hcirc
      field_simp at this
      linear_combination this
    have E : N w0 = N 0 + w0 * dslope N 0 0 := by
      have := (mul_eq_zero.1 h2).resolve_left hpi
      linear_combination this
    have hQd : HasDerivAt (fun w => Q w w0) (-w0 / 3) 0 := by
      have h := ((((hasDerivAt_pow 2 (0 : ℂ)).add ((hasDerivAt_id' (0 : ℂ)).mul_const w0)).add_const
        (w0 ^ 2)).div_const 3).const_sub 1
      rw [show -w0 / 3 = -((((2 : ℕ) : ℂ) * 0 ^ (2 - 1) + 1 * w0) / 3) by simp; ring]
      exact h
    have hNder : HasDerivAt N ((deriv T 0 * Q 0 w0 - T 0 * (-w0 / 3)) / Q 0 w0 ^ 2) 0 :=
      (hTd 0 h00).hasDerivAt.div hQd (Q_ne (by simp) hw0)
    rw [dslope_same, hNder.deriv] at E
    have hQww : Q w0 w0 = 1 - w0 ^ 2 := by unfold Q; ring
    have hQ0w : Q 0 w0 = 1 - w0 ^ 2 / 3 := by unfold Q; ring
    have hne1 : (1 : ℂ) - w0 ^ 2 ≠ 0 := by
      intro h
      have h' : w0 ^ 2 = 1 := (sub_eq_zero.1 h).symm
      have : ‖w0 ^ 2‖ = 1 := by rw [h']; simp
      rw [norm_pow] at this
      nlinarith [norm_nonneg w0]
    have hne2 : (1 : ℂ) - w0 ^ 2 / 3 ≠ 0 := by rw [← hQ0w]; exact Q_ne (by simp) hw0
    have hne3 : Q w0 0 ≠ 0 := Q_ne hw0.le h00
    have E' : T w0 / Q w0 w0 = T 0 / Q 0 w0 +
        w0 * ((deriv T 0 * Q 0 w0 - T 0 * (-w0 / 3)) / Q 0 w0 ^ 2) := E
    rw [hQww, hQ0w, hT0, ← hτ] at E'
    have key : (1 + w0 * g w0) * H w0 / Q w0 0 = T w0 / (1 - w0 ^ 2) := by
      simp only [hT]
      field_simp
    rw [key, E']
    simp only [hR]
    ring
  have hLc : ContinuousOn (fun w => (1 + w * g w) * H w / Q w 0) (Metric.closedBall 0 1) := by
    refine ContinuousOn.div ?_ (hQc 0).continuousOn (fun w hw => Q_ne ((hcball w).1 hw) h00)
    exact (continuousOn_const.add (continuousOn_id.mul hgK)).mul hHK
  have lim : ∀ s : ℂ, ‖s‖ = 1 → (1 - s ^ 2 / 3) ≠ 0 →
      (1 + s * g s) * H s / Q s 0 - R s = 0 := by
    intro s hs hq
    apply lim_zero (f := fun w => (1 + w * g w) * H w / Q w 0 - R w) hs
    · refine ContinuousWithinAt.sub (hLc s ((hcball s).2 hs.le)) ?_
      apply ContinuousAt.continuousWithinAt
      simp only [hR]
      fun_prop (disch := first | assumption | exact pow_ne_zero 2 hq | norm_num)
    · intro w hw hw0
      simp only [rel w hw hw0, sub_self]
  have e1 := lim 1 (by simp) (by norm_num)
  have e2 := lim (-1) (by simp) (by norm_num)
  rw [H_one] at e1
  rw [H_neg_one] at e2
  simp only [hR] at e1 e2
  norm_num at e1 e2
  have : (9 / 2 : ℂ) = 0 := by linear_combination (-1) * e1 - e2
  norm_num at this
