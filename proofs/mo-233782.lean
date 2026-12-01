import OMAStatements.S_mo_233782
import Mathlib

namespace OMA.S_mo_233782.Aux

noncomputable def kap : ℝ := 4 * Real.pi / 3

noncomputable def gf (R u : ℝ) : ℝ :=
  if u ≤ R ^ 2 then kap / 2 * u - 3 * kap / 2 * R ^ 2 else -(u ^ (-(1 / 2) : ℝ))

noncomputable def gd (R u : ℝ) : ℝ := 1 / 2 * (max u (R ^ 2)) ^ (-(3 / 2) : ℝ)

lemma pow_two_rpow {R : ℝ} (hR : 0 < R) (y : ℝ) : (R ^ 2) ^ y = R ^ (2 * y) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  norm_num

lemma key1 {R : ℝ} (hR : 0 < R) : (R ^ 2) ^ (-(1 / 2) : ℝ) = R⁻¹ := by
  rw [pow_two_rpow hR, show (2:ℝ) * (-(1/2)) = -1 by norm_num, Real.rpow_neg_one]

lemma key3 {R : ℝ} (hR : 0 < R) : (R ^ 2) ^ (-(3 / 2) : ℝ) = (R ^ 3)⁻¹ := by
  rw [pow_two_rpow hR, show (2 : ℝ) * (-(3 / 2)) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hR.le, Real.rpow_natCast]

lemma hasDeriv_gf {R : ℝ} (hR : 0 < R) (hk : kap * R ^ 3 = 1) (u : ℝ) :
    HasDerivAt (gf R) (gd R u) u := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hlin : ∀ v, HasDerivAt (fun u : ℝ => kap / 2 * u - 3 * kap / 2 * R ^ 2) (kap / 2) v := by
    intro v
    simpa using ((hasDerivAt_id v).const_mul (kap / 2)).sub_const (3 * kap / 2 * R ^ 2)
  have hh : ∀ v, 0 < v → HasDerivAt (fun u : ℝ => -(u ^ (-(1 / 2) : ℝ)))
      (1 / 2 * v ^ (-(3 / 2) : ℝ)) v := by
    intro v hv
    have := (Real.hasDerivAt_rpow_const (p := -(1 / 2)) (Or.inl hv.ne')).neg
    have e : -(-(1 / 2) * v ^ (-(1 / 2) - 1 : ℝ)) = 1 / 2 * v ^ (-(3 / 2) : ℝ) := by norm_num
    rw [e] at this
    exact this
  have hgdR : gd R (R ^ 2) = kap / 2 := by
    simp only [gd, max_self]
    rw [key3 hR, ← (eq_inv_of_mul_eq_one_left hk)]
    ring
  rcases lt_trichotomy u (R ^ 2) with h | h | h
  · have hgd : gd R u = kap / 2 := by rw [← hgdR]; simp only [gd, max_eq_right h.le, max_self]
    rw [hgd]
    apply (hlin u).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with v hv
    simp [gf, le_of_lt (show v < R ^ 2 from hv)]
  · subst h
    rw [hgdR]
    have h1 : HasDerivWithinAt (gf R) (kap / 2) (Set.Iic (R ^ 2)) (R ^ 2) := by
      apply (hlin _).hasDerivWithinAt.congr
      · intro v hv; simp [gf, show v ≤ R ^ 2 from hv]
      · simp [gf]
    have hval : kap * R ^ 2 = R⁻¹ := by
      field_simp; linarith
    have h2 : HasDerivWithinAt (gf R) (kap / 2) (Set.Ici (R ^ 2)) (R ^ 2) := by
      have := (hh (R ^ 2) hR2).hasDerivWithinAt (s := Set.Ici (R ^ 2))
      have e : 1 / 2 * (R ^ 2) ^ (-(3 / 2) : ℝ) = kap / 2 := by
        rw [← hgdR]; simp only [gd, max_self]
      rw [e] at this
      apply this.congr
      · intro v hv
        rcases eq_or_lt_of_le (show R ^ 2 ≤ v from hv) with hv' | hv'
        · subst hv'
          simp only [gf, le_refl, if_true, key1 hR]
          rw [← hval]; ring
        · simp [gf, not_le.mpr hv']
      · simp only [gf, le_refl, if_true, key1 hR]
        rw [← hval]; ring
    have := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hgd : gd R u = 1 / 2 * u ^ (-(3 / 2) : ℝ) := by simp only [gd, max_eq_left h.le]
    rw [hgd]
    apply (hh u (hR2.trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with v hv
    simp [gf, not_le.mpr (show R ^ 2 < v from hv)]

lemma cont_gd {R : ℝ} (hR : 0 < R) : Continuous (gd R) := by
  unfold gd
  apply Continuous.mul continuous_const
  apply Continuous.rpow_const (continuous_id.max continuous_const)
  intro x
  left
  have : 0 < R ^ 2 := by positivity
  exact (lt_of_lt_of_le this (le_max_right _ _)).ne'

lemma hasDeriv_gd_lt {R : ℝ} (u : ℝ) (h : u < R ^ 2) : HasDerivAt (gd R) 0 u := by
  apply (hasDerivAt_const u (gd R (R ^ 2))).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds h] with v hv
  simp [gd, max_eq_right (le_of_lt (show v < R ^ 2 from hv))]

lemma hasDeriv_gd_gt {R : ℝ} (hR : 0 < R) (u : ℝ) (h : R ^ 2 < u) :
    HasDerivAt (gd R) (-(3 / 4) * u ^ (-(5 / 2) : ℝ)) u := by
  have hu : 0 < u := lt_trans (by positivity) h
  have := (Real.hasDerivAt_rpow_const (p := -(3 / 2)) (Or.inl hu.ne')).const_mul (1 / 2)
  have e : (1 / 2 : ℝ) * (-(3 / 2) * u ^ (-(3 / 2) - 1 : ℝ)) = -(3 / 4) * u ^ (-(5 / 2) : ℝ) := by
    norm_num; ring
  rw [e] at this
  apply this.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with v hv
  simp [gd, max_eq_left (le_of_lt (show R ^ 2 < v from hv))]

lemma line_eq (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, EuclideanSpace.inner_single_right,
    PiLp.norm_single]
  simp
  ring

lemma norm_sq3 (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma lap {R : ℝ} (hR : 0 < R) (hk : kap * R ^ 3 = 1) (x : EuclideanSpace ℝ (Fin 3))
    (g2 : ℝ) (hg2 : HasDerivAt (gd R) g2 (‖x‖ ^ 2)) :
    OMA.S_mo_233782.hasLaplacianAt (fun y => gf R (‖y‖ ^ 2)) x
      (4 * g2 * ‖x‖ ^ 2 + 6 * gd R (‖x‖ ^ 2)) := by
  set Q := ‖x‖ ^ 2 with hQ
  refine ⟨fun i => g2 * (2 * x i) * (2 * x i) + gd R Q * 2, ?_, ?_⟩
  · intro i
    have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Q + 2 * t * x i + t ^ 2) (2 * x i + 2 * t) t := by
      intro t
      have := ((((hasDerivAt_id t).const_mul 2).mul_const (x i)).const_add Q).add
        (hasDerivAt_pow 2 t)
      refine HasDerivAt.congr_deriv (f := fun t : ℝ => Q + 2 * t * x i + t ^ 2) this ?_
      norm_num
    have hfun : (fun t : ℝ => gf R (‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)) =
        fun t => gf R (Q + 2 * t * x i + t ^ 2) := by
      funext t; rw [line_eq]
    have hder : deriv (fun t : ℝ => gf R (‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)) =
        fun t => gd R (Q + 2 * t * x i + t ^ 2) * (2 * x i + 2 * t) := by
      rw [hfun]; funext t
      exact ((hasDeriv_gf hR hk _).comp t (hq t)).deriv
    rw [hder]
    have h0 : (Q + 2 * 0 * x i + 0 ^ 2) = Q := by ring
    have hg2' : HasDerivAt (gd R) g2 (Q + 2 * 0 * x i + 0 ^ 2) := by rw [h0]; exact hg2
    have hc := hg2'.comp (0 : ℝ) (hq 0)
    have hl : HasDerivAt (fun t : ℝ => 2 * x i + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * x i)
    have := hc.mul hl
    refine HasDerivAt.congr_deriv
      (f := fun t => gd R (Q + 2 * t * x i + t ^ 2) * (2 * x i + 2 * t)) this ?_
    rw [Function.comp_apply, h0]
    ring
  · simp only [Fin.sum_univ_three]
    rw [hQ, norm_sq3]
    ring

end OMA.S_mo_233782.Aux

open OMA.S_mo_233782.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro h
  obtain ⟨R, hR, hR3⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 3 = 3 / (4 * Real.pi) := by
    refine ⟨(3 / (4 * Real.pi)) ^ ((3 : ℕ)⁻¹ : ℝ), by positivity, ?_⟩
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hk : kap * R ^ 3 = 1 := by
    rw [hR3, kap]; field_simp
  have hR2 : 0 < R ^ 2 := by positivity
  have hg : ∀ u, HasDerivAt (gf R) (gd R u) u := hasDeriv_gf hR hk
  have hC1 : ContDiff ℝ 1 (gf R) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u => (hg u).differentiableAt, ?_⟩
    have : deriv (gf R) = gd R := by funext u; exact (hg u).deriv
    rw [this]; exact cont_gd hR
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => gf R (‖y‖ ^ 2) with hφ
  have hφC : ContDiff ℝ 1 φ := hC1.comp (contDiff_norm_sq ℝ)
  have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) := convex_ball _ _
  have : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hconv.contractibleSpace ⟨0, Metric.mem_ball_self hR⟩
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      Metric.closedBall 0 R := closure_ball 0 hR.ne'
  have hvol : MeasureTheory.volume (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)) = 1 := by
    rw [hcl, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity), hR3]
    rw [show 3 / (4 * Real.pi) * (Real.pi * 4 / 3) = 1 by field_simp]
    simp
  have htend : Filter.Tendsto φ (Filter.cocompact _) (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2)
        (Filter.cocompact _) Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_norm_cocompact_atTop
    have h2 : Filter.Tendsto (gf R) Filter.atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).neg
      rw [neg_zero] at this
      apply this.congr'
      filter_upwards [Filter.eventually_gt_atTop (R ^ 2)] with u hu
      simp [gf, not_le.mpr hu]
    exact h2.comp h1
  have hout : ∀ x, x ∉ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
      OMA.S_mo_233782.hasLaplacianAt φ x 0 := by
    intro x hx
    rw [hcl, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hQ : R ^ 2 < ‖x‖ ^ 2 := by gcongr
    have hQpos : 0 < ‖x‖ ^ 2 := hR2.trans hQ
    have := lap hR hk x _ (hasDeriv_gd_gt hR _ hQ)
    convert this using 1
    simp only [gd, max_eq_left hQ.le]
    have e : (‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_add_one hQpos.ne']; norm_num
    linear_combination 3 * e
  have hin : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      OMA.S_mo_233782.hasLaplacianAt φ x (4 * Real.pi) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hQ : ‖x‖ ^ 2 < R ^ 2 := by gcongr
    have := lap hR hk x _ (hasDeriv_gd_lt _ hQ)
    convert this using 1
    simp only [gd, max_eq_right hQ.le]
    rw [key3 hR, ← (eq_inv_of_mul_eq_one_left hk), kap]; ring
  have H := h (Metric.ball 0 R) φ Metric.isOpen_ball inferInstance hvol hφC htend hout hin
  rw [hcl] at H
  have hle : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, φ x ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (-R⁻¹) := by
    apply MeasureTheory.setIntegral_mono_on
    · exact hφC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    · exact measurableSet_closedBall
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hQ : ‖x‖ ^ 2 ≤ R ^ 2 := by gcongr
      simp only [hφ, gf, if_pos hQ]
      have hval : kap * R ^ 2 = R⁻¹ := by field_simp; linarith
      have hk0 : 0 < kap := by unfold kap; positivity
      nlinarith
  rw [MeasureTheory.setIntegral_const] at hle
  have hvr : MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) = 1 := by
    rw [MeasureTheory.measureReal_def, ← hcl, hvol]; simp
  rw [hvr, one_smul] at hle
  have hcube : (4 * Real.pi / 3) ^ (1 / 3 : ℝ) = R⁻¹ := by
    have : 4 * Real.pi / 3 = R⁻¹ ^ 3 := by
      rw [inv_pow, hR3]; field_simp
    rw [this, show (1 / 3 : ℝ) = ((3 : ℕ)⁻¹ : ℝ) by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [hcube] at H
  have : 0 < R⁻¹ := by positivity
  linarith
