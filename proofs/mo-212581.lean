import OMAStatements.S_mo_212581
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_212581

private def cOp : Fin (1 + 1) → ℝ → ℝ := ![fun _ => 0, fun x => x]

private noncomputable def stepU : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ => 1)

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

private lemma cOp_contDiff (k : Fin (1 + 1)) : ContDiff ℝ (⊤ : ℕ∞) (cOp k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_id

private lemma formalTranspose_cOp (φ : ℝ → ℝ) (x : ℝ) :
    (∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => cOp k t * φ t) x) =
      -deriv (fun t => t * φ t) x := by
  rw [Fin.sum_univ_two]
  simp [cOp, iteratedDeriv_one]

private lemma ae_ne_zero_Ioc : ∀ᵐ x ∂(volume.restrict (Set.Ioc (-1 : ℝ) 0)), x ≠ (0 : ℝ) := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 0
  filter_upwards [h0] with x hx _
  exact hx

private lemma stepU_inDistKer : OMA.S_mo_212581.InDistKer (-1) 1 cOp stepU := by
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable stepU (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (aestronglyMeasurable_const).indicator measurableSet_Icc
    exact MemLp.of_bound hmeas 1 (ae_of_all _ fun x => by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [stepU, hx]
      · simp [stepU, hx])
  · intro φ hφ _ hsupp
    simp_rw [formalTranspose_cOp]
    have hcont : Continuous (fun x => deriv (fun t => t * φ t) x) :=
      ((contDiff_id.mul hφ).continuous_deriv one_le_infty)
    have hae1 : (fun x => stepU x * -deriv (fun t => t * φ t) x) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 0)]
        fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with x hx hne0
      have hxnot : x ∉ Set.Icc (0 : ℝ) 1 := by
        intro hmem
        exact hne0 (le_antisymm hx.2 hmem.1)
      simp [stepU, hxnot]
    have hint1 : IntervalIntegrable (fun x => stepU x * -deriv (fun t => t * φ t) x) volume (-1) 0 := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact hae1.symm
    have hint2 : IntervalIntegrable (fun x => stepU x * -deriv (fun t => t * φ t) x) volume 0 1 := by
      refine (hcont.neg.intervalIntegrable 0 1).congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
      simp [stepU, hx']
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hI1 : ∫ x in (-1 : ℝ)..0, stepU x * -deriv (fun t => t * φ t) x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_congr_ae hae1]
      exact integral_zero _ _
    have hI2 : ∫ x in (0 : ℝ)..1, stepU x * -deriv (fun t => t * φ t) x = 0 := by
      have hcongr : ∫ x in (0 : ℝ)..1, stepU x * -deriv (fun t => t * φ t) x =
          ∫ x in (0 : ℝ)..1, -deriv (fun t => t * φ t) x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        simp [stepU, hx]
      rw [hcongr, intervalIntegral.integral_neg]
      have hftc : ∫ x in (0 : ℝ)..1, deriv (fun t => t * φ t) x = 1 * φ 1 - 0 * φ 0 := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * φ t)
          (fun x _ => ((contDiff_id.mul hφ).differentiable (by simp) x).hasDerivAt)
          (hcont.intervalIntegrable 0 1)
      rw [hftc]
      have hφ1 : φ 1 = 0 := by
        by_contra hne
        have h1oo := hsupp (subset_tsupport φ hne)
        linarith [h1oo.2]
      simp [hφ1]
    rw [hI1, hI2, add_zero]

private lemma deriv_continuousOn_Ioo {v : ℝ → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1)) :
    ContinuousOn (deriv v) (Set.Ioo (-1) 1) := by
  have h1 : ContDiffOn ℝ 0 (deriv v) (Set.Ioo (-1) 1) :=
    (hv.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by simp)
  exact h1.continuousOn

private lemma ibp_smooth_ker {v : ℝ → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1))
    (hker : OMA.S_mo_212581.InDistKer (-1) 1 cOp v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcomp : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Set.Ioo (-1) 1) :
    ∫ x in (-1 : ℝ)..1, (x * deriv v x) * φ x = 0 := by
  have hdv_cont : ContinuousOn (deriv v) (Set.Ioo (-1) 1) := deriv_continuousOn_Ioo hv
  have h1 : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => v t * (t * φ t))
        (deriv v x * (x * φ x) + v x * deriv (fun t => t * φ t) x) x := by
    intro x _
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · have hv_at : ContDiffAt ℝ (⊤ : ℕ∞) v x := hv.contDiffAt (Icc_mem_nhds hx.1 hx.2)
      have hv_d : HasDerivAt v (deriv v x) x := (hv_at.differentiableAt (by simp)).hasDerivAt
      have hφ_d : HasDerivAt (fun t => t * φ t) (deriv (fun t => t * φ t) x) x :=
        ((contDiff_id.mul hφ).differentiable (by simp) x).hasDerivAt
      exact hv_d.mul hφ_d
    · have hxnot : x ∉ tsupport φ := fun hm => hx (hsupp hm)
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
      have hev_mul : (fun t => t * φ t) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev] with t ht
        simp [ht]
      have hev_g : (fun t => v t * (t * φ t)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev] with t ht
        simp [ht]
      have hφx : φ x = 0 := hev.self_of_nhds
      have hd0 : deriv (fun t => t * φ t) x = 0 := by
        rw [hev_mul.deriv_eq]
        simp
      rw [hφx, hd0]
      simp only [mul_zero, add_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev_g
  have hcont1 : ContinuousOn (fun x => deriv v x * (x * φ x)) (Set.Icc (-1) 1) := by
    intro x _
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · have hdv : ContinuousAt (deriv v) x := hdv_cont.continuousAt (isOpen_Ioo.mem_nhds hx)
      exact (hdv.mul (continuousAt_id.mul hφ.continuous.continuousAt)).continuousWithinAt
    · have hxnot : x ∉ tsupport φ := fun hm => hx (hsupp hm)
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
      have hev1 : (fun t => deriv v t * (t * φ t)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev] with t ht
        simp [ht]
      exact (continuousAt_const.congr hev1.symm).continuousWithinAt
  have hcont2 : ContinuousOn (fun x => v x * deriv (fun t => t * φ t) x) (Set.Icc (-1) 1) :=
    hv.continuousOn.mul ((contDiff_id.mul hφ).continuous_deriv one_le_infty).continuousOn
  have hi1 : IntervalIntegrable (fun x => deriv v x * (x * φ x)) volume (-1) 1 :=
    hcont1.intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable (fun x => v x * deriv (fun t => t * φ t) x) volume (-1) 1 :=
    hcont2.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hi1.add hi2)
  have hφ1 : φ 1 = 0 := by
    by_contra hne
    linarith [(hsupp (subset_tsupport φ hne)).2]
  have hφm1 : φ (-1) = 0 := by
    by_contra hne
    linarith [(hsupp (subset_tsupport φ hne)).1]
  rw [hφ1, hφm1] at hftc
  simp only [mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hker_eq := hker.2 φ hφ hcomp hsupp
  simp_rw [formalTranspose_cOp] at hker_eq
  have hker_eq' : ∫ x in (-1 : ℝ)..1, v x * deriv (fun t => t * φ t) x = 0 := by
    have : (fun x => v x * -deriv (fun t => t * φ t) x) =
        fun x => -(v x * deriv (fun t => t * φ t) x) := by ext x; ring
    rw [this, intervalIntegral.integral_neg] at hker_eq
    linarith
  rw [hker_eq', add_zero] at hftc
  have heq : (fun x => (x * deriv v x) * φ x) = fun x => deriv v x * (x * φ x) := by
    ext x; ring
  rw [heq]
  exact hftc

private lemma smooth_ker_const {v : ℝ → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1))
    (hker : OMA.S_mo_212581.InDistKer (-1) 1 cOp v) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, v x = v 0 := by
  have hdv_cont : ContinuousOn (deriv v) (Set.Ioo (-1) 1) := deriv_continuousOn_Ioo hv
  have hxdv : ∀ x₀ ∈ Set.Ioo (-1 : ℝ) 1, x₀ * deriv v x₀ = 0 := by
    intro x₀ hx₀
    by_contra hne
    set s : ℝ := if 0 < x₀ * deriv v x₀ then 1 else -1
    have hspos : 0 < s * (x₀ * deriv v x₀) := by
      dsimp only [s]
      split_ifs with h
      · linarith
      · have hlt : x₀ * deriv v x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
        nlinarith
    have hcont_g : ContinuousAt (fun x => s * (x * deriv v x)) x₀ :=
      continuousAt_const.mul (continuousAt_id.mul (hdv_cont.continuousAt (isOpen_Ioo.mem_nhds hx₀)))
    have hnhds1 : ∀ᶠ x in 𝓝 x₀, 0 < s * (x * deriv v x) :=
      hcont_g.eventually (isOpen_Ioi.mem_nhds hspos)
    have hnhds2 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds hx₀
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp (hnhds1.and hnhds2)
    set R : ℝ := δ / 2
    have hRpos : 0 < R := half_pos hδpos
    have hcb : Metric.closedBall x₀ R ⊆ Metric.ball x₀ δ :=
      Metric.closedBall_subset_ball (half_lt_self hδpos)
    let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hRpos, half_lt_self hRpos⟩
    have hsupp_b : tsupport b ⊆ Set.Ioo (-1 : ℝ) 1 := by
      rw [b.tsupport_eq]
      exact fun x hx => (hball (hcb hx)).2
    have hint0 : ∫ x in (-1 : ℝ)..1, (x * deriv v x) * b x = 0 :=
      ibp_smooth_ker hv hker b.contDiff b.hasCompactSupport hsupp_b
    have hint0' : ∫ x in (-1 : ℝ)..1, (s * (x * deriv v x)) * b x = 0 := by
      have : (fun x => (s * (x * deriv v x)) * b x) = fun x => s * ((x * deriv v x) * b x) := by
        ext x; ring
      rw [this, intervalIntegral.integral_const_mul, hint0, mul_zero]
    have hcont_prod : ContinuousOn (fun x => (s * (x * deriv v x)) * b x) (Set.Icc (-1) 1) := by
      intro x _
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · have hdv_x : ContinuousAt (deriv v) x := hdv_cont.continuousAt (isOpen_Ioo.mem_nhds hx)
        exact ((continuousAt_const.mul (continuousAt_id.mul hdv_x)).mul
          b.continuous.continuousAt).continuousWithinAt
      · have hxnot : x ∉ tsupport b := fun hm => hx (hsupp_b hm)
        have hev : (b : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
        have hevp : (fun t => (s * (t * deriv v t)) * b t) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev] with t ht
          simp [ht]
        exact (continuousAt_const.congr hevp.symm).continuousWithinAt
    have hnonneg : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ (s * (x * deriv v x)) * b x := by
      intro x _
      by_cases hxb : x ∈ Metric.closedBall x₀ R
      · exact mul_nonneg (le_of_lt (hball (hcb hxb)).1) b.nonneg
      · have : b x = 0 := by
          by_contra hne0
          have : x ∈ tsupport b := subset_tsupport b hne0
          rw [b.tsupport_eq] at this
          exact hxb this
        simp [this]
    have hpos_x0 : 0 < (s * (x₀ * deriv v x₀)) * b x₀ := by
      have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (half_pos hRpos)))
      rw [hb1, mul_one]
      exact hspos
    have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, (s * (x * deriv v x)) * b x :=
      intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont_prod hnonneg
        ⟨x₀, ⟨le_of_lt hx₀.1, le_of_lt hx₀.2⟩, hpos_x0⟩
    linarith
  intro x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hcont : ContinuousOn v (Set.Icc x 0) :=
      hv.continuousOn.mono fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 (by norm_num)⟩
    have hdiff : DifferentiableOn ℝ v (Set.Ioo x 0) := fun t ht => by
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, lt_trans ht.2 (by norm_num)⟩
      exact ((hv.contDiffAt (Icc_mem_nhds ht'.1 ht'.2)).differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hlt hcont hdiff
    have hc' : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hc.1, lt_trans hc.2 (by norm_num)⟩
    have hcd : deriv v c = 0 := by
      have h0 := hxdv c hc'
      have hcne : c ≠ 0 := ne_of_lt hc.2
      exact (mul_eq_zero.mp h0).resolve_left hcne
    rw [hcd] at hslope
    have hne : (0 : ℝ) - x ≠ 0 := by linarith
    have : v 0 - v x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith
  · rfl
  · have hcont : ContinuousOn v (Set.Icc 0 x) :=
      hv.continuousOn.mono fun t ht => ⟨le_trans (by norm_num) ht.1, le_trans ht.2 hx.2⟩
    have hdiff : DifferentiableOn ℝ v (Set.Ioo 0 x) := fun t ht => by
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans (by norm_num) ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      exact ((hv.contDiffAt (Icc_mem_nhds ht'.1 ht'.2)).differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hgt hcont hdiff
    have hc' : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans (by norm_num) hc.1, lt_of_lt_of_le hc.2 hx.2⟩
    have hcd : deriv v c = 0 := by
      have h0 := hxdv c hc'
      have hcne : c ≠ 0 := ne_of_gt hc.1
      exact (mul_eq_zero.mp h0).resolve_left hcne
    rw [hcd] at hslope
    have hne : x - (0 : ℝ) ≠ 0 := by linarith
    have : v x - v 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith

end OMA.P_mo_212581

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro hall
  obtain ⟨v, hv_smooth, hv_ker, hv_dist⟩ :=
    hall (-1) 1 (by norm_num) 1 OMA.P_mo_212581.cOp OMA.P_mo_212581.cOp_contDiff
      OMA.P_mo_212581.stepU OMA.P_mo_212581.stepU_inDistKer (1 / 2) (by norm_num)
  have hv_const := OMA.P_mo_212581.smooth_ker_const hv_smooth hv_ker
  set c := v 0
  have hae1 : (fun x => (OMA.P_mo_212581.stepU x - v x) ^ 2) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 0)]
      fun _ => c ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, OMA.P_mo_212581.ae_ne_zero_Ioc] with x hx hne0
    have hxnot : x ∉ Set.Icc (0 : ℝ) 1 := by
      intro hmem
      exact hne0 (le_antisymm hx.2 hmem.1)
    have hvx : v x = c := hv_const x ⟨le_of_lt hx.1, le_trans hx.2 (by norm_num)⟩
    simp [OMA.P_mo_212581.stepU, hxnot, hvx]
  have hint1 : IntervalIntegrable (fun x => (OMA.P_mo_212581.stepU x - v x) ^ 2) volume (-1) 0 := by
    refine (intervalIntegrable_const (c := c ^ 2)).congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hae1.symm
  have hint2 : IntervalIntegrable (fun x => (OMA.P_mo_212581.stepU x - v x) ^ 2) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 - c) ^ 2)).congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
    have hvx : v x = c := hv_const x ⟨le_trans (by norm_num) (le_of_lt hx.1), hx.2⟩
    simp [OMA.P_mo_212581.stepU, hxmem, hvx]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at hv_dist
  have hI1 : ∫ x in (-1 : ℝ)..0, (OMA.P_mo_212581.stepU x - v x) ^ 2 = c ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_congr_ae hae1]
    simp
  have hI2 : ∫ x in (0 : ℝ)..1, (OMA.P_mo_212581.stepU x - v x) ^ 2 = (1 - c) ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..1, (OMA.P_mo_212581.stepU x - v x) ^ 2 =
        ∫ _ in (0 : ℝ)..1, (1 - c) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hvx : v x = c := hv_const x ⟨le_trans (by norm_num) hx.1, hx.2⟩
      simp [OMA.P_mo_212581.stepU, hx, hvx]
    rw [hcongr]
    simp
  rw [hI1, hI2] at hv_dist
  nlinarith [sq_nonneg (c - 1 / 2)]
