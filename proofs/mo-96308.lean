import OMAStatements.S_mo_96308
import Mathlib

namespace OMA.MO96308
open Real Polynomial Filter Topology

noncomputable def osc (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹) * expNegInvGlue x

theorem osc_tendsto (p q : ℝ[X]) : Tendsto (osc p q) (𝓝 0) (𝓝 0) := by
  have h1 := expNegInvGlue.tendsto_polynomial_inv_mul_zero p
  have h2 := expNegInvGlue.tendsto_polynomial_inv_mul_zero q
  have h3 : Tendsto (fun x => |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x|)
      (𝓝 0) (𝓝 0) := by
    simpa using h1.abs.add h2.abs
  refine squeeze_zero_norm (fun x => ?_) h3
  rw [Real.norm_eq_abs]
  have hs := Real.abs_sin_le_one x⁻¹
  have hc := Real.abs_cos_le_one x⁻¹
  have e : osc p q x = p.eval x⁻¹ * expNegInvGlue x * Real.sin x⁻¹
      + q.eval x⁻¹ * expNegInvGlue x * Real.cos x⁻¹ := by
    unfold osc; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (q.eval x⁻¹ * expNegInvGlue x)]
  have a1 := mul_le_of_le_one_right (abs_nonneg (p.eval x⁻¹ * expNegInvGlue x)) hs
  have a2 := mul_le_of_le_one_right (abs_nonneg (q.eval x⁻¹ * expNegInvGlue x)) hc
  linarith

theorem osc_hasDerivAt (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (osc p q)
      (osc (X ^ 2 * (p - derivative p + q)) (X ^ 2 * (q - derivative q - p)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h0 : osc (X ^ 2 * (p - derivative p + q)) (X ^ 2 * (q - derivative q - p)) x = 0 := by
      unfold osc; rw [expNegInvGlue.zero_of_nonpos hx.le, mul_zero]
    rw [h0]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    unfold osc; rw [expNegInvGlue.zero_of_nonpos hy.le, mul_zero]
  · have h0 : osc (X ^ 2 * (p - derivative p + q)) (X ^ 2 * (q - derivative q - p)) 0 = 0 := by
      simp [osc]
    have hz : osc p q 0 = 0 := by simp [osc]
    rw [h0, hasDerivAt_iff_tendsto_slope]
    refine ((osc_tendsto (p * X) (q * X)).mono_left inf_le_left).congr fun x => ?_
    rw [slope_def_field, hz]
    simp only [osc, eval_mul, eval_X, sub_zero]
    ring
  · have hd := ((((p.hasDerivAt x⁻¹).mul (Real.hasDerivAt_sin x⁻¹)).add
      ((q.hasDerivAt x⁻¹).mul (Real.hasDerivAt_cos x⁻¹))).mul
        (hasDerivAt_neg x⁻¹).exp).comp x (hasDerivAt_inv hx.ne')
    have heq : osc p q =ᶠ[𝓝 x] (((fun x => eval x p) * Real.sin + (fun x => eval x q) * Real.cos)
        * fun x => rexp (-x)) ∘ Inv.inv := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [osc, expNegInvGlue, hy.not_ge]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp [osc, expNegInvGlue, hx.not_ge]
    ring

theorem osc_contDiff (m : ℕ) : ∀ p q : ℝ[X], ContDiff ℝ m (osc p q) := by
  induction m with
  | zero =>
    intro p q
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (osc_hasDerivAt p q x).continuousAt)
  | succ m ihm =>
    intro p q
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun x => (osc_hasDerivAt p q x).differentiableAt, by simp, ?_⟩
    have hd : deriv (osc p q)
        = osc (X ^ 2 * (p - derivative p + q)) (X ^ 2 * (q - derivative q - p)) :=
      funext fun x => (osc_hasDerivAt p q x).deriv
    rw [hd]
    exact ihm _ _

noncomputable def aF (t : ℝ) : ℝ := osc 1 0 t
noncomputable def bF (t : ℝ) : ℝ := expNegInvGlue t ^ 2
noncomputable def qF (t : ℝ) : ℝ := aF t ^ 2 + bF t ^ 2
noncomputable def cF (t : ℝ) : ℝ := (1 - qF t) / (1 + qF t)
noncomputable def sF (t : ℝ) : ℝ := 2 * aF t / (1 + qF t)
noncomputable def rF (t : ℝ) : ℝ := 2 * bF t / (1 + qF t)
noncomputable def AF (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(cF t : ℂ) + (sF t : ℂ) * Complex.I, (rF t : ℂ) * Complex.I;
     (rF t : ℂ) * Complex.I, (cF t : ℂ) - (sF t : ℂ) * Complex.I]

theorem aF_pos {t : ℝ} (ht : 0 < t) : aF t = Real.sin t⁻¹ * Real.exp (-t⁻¹) := by
  simp [aF, osc, expNegInvGlue, ht.not_ge]

theorem bF_pos {t : ℝ} (ht : 0 < t) : bF t = Real.exp (-t⁻¹) ^ 2 := by
  simp [bF, expNegInvGlue, ht.not_ge]

theorem qF_nonneg (t : ℝ) : 0 ≤ qF t := by unfold qF; positivity

theorem qF_ne (t : ℝ) : 1 + qF t ≠ 0 := by have := qF_nonneg t; positivity

theorem hid_aux (a b : ℝ) : ((1 - (a ^ 2 + b ^ 2)) / (1 + (a ^ 2 + b ^ 2))) ^ 2
    + (2 * a / (1 + (a ^ 2 + b ^ 2))) ^ 2 + (2 * b / (1 + (a ^ 2 + b ^ 2))) ^ 2 = 1 := by
  have h : 1 + (a ^ 2 + b ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem hid (t : ℝ) : cF t ^ 2 + sF t ^ 2 + rF t ^ 2 = 1 := hid_aux (aF t) (bF t)

theorem smooth_real (m : ℕ) : ContDiff ℝ m cF ∧ ContDiff ℝ m sF ∧ ContDiff ℝ m rF := by
  have ha : ContDiff ℝ m aF := osc_contDiff m 1 0
  have hb : ContDiff ℝ m bF :=
    (contDiff_all_iff_nat.1 (fun n => expNegInvGlue.contDiff) m).pow 2
  have hq : ContDiff ℝ m qF := (ha.pow 2).add (hb.pow 2)
  have hden : ContDiff ℝ m (fun t => 1 + qF t) := contDiff_const.add hq
  exact ⟨(contDiff_const.sub hq).div hden qF_ne, (contDiff_const.mul ha).div hden qF_ne,
    (contDiff_const.mul hb).div hden qF_ne⟩

theorem AF_smooth (m : ℕ) (i j : Fin 2) : ContDiff ℝ m (fun t => AF t i j) := by
  obtain ⟨hc, hs, hr⟩ := smooth_real m
  have hcC : ContDiff ℝ m (fun t => (cF t : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  have hsC : ContDiff ℝ m (fun t => (sF t : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  have hrC : ContDiff ℝ m (fun t => (rF t : ℂ)) := Complex.ofRealCLM.contDiff.comp hr
  fin_cases i <;> fin_cases j
  · exact hcC.add (hsC.mul contDiff_const)
  · exact hrC.mul contDiff_const
  · exact hrC.mul contDiff_const
  · exact hcC.sub (hsC.mul contDiff_const)

theorem AF_unitary (t : ℝ) : AF t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h := hid t
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AF, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    (try constructor) <;> (try nlinarith [h])

theorem AF_trace (t : ℝ) : (AF t).trace = ((2 * cF t : ℝ) : ℂ) := by
  simp [AF, Matrix.trace_fin_two]
  ring

theorem AF_det (t : ℝ) : (AF t).det = 1 := by
  have h := hid t
  have hC : ((cF t ^ 2 + sF t ^ 2 + rF t ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  simp only [AF, Matrix.det_fin_two_of]
  push_cast at hC
  linear_combination hC + (-(sF t : ℂ) ^ 2 - (rF t : ℂ) ^ 2) * Complex.I_sq


set_option maxHeartbeats 1000000 in
theorem noRoot (ε : ℝ) (hε : 0 < ε) (ψ : ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ (Set.Ioo (-ε) ε))
    (hsq : ∀ t ∈ Set.Ioo (-ε) ε, ψ t ^ 2 = aF t ^ 2 + bF t ^ 2) : False := by
  have hopen : IsOpen (Set.Ioo (-ε) ε) := isOpen_Ioo
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen hopen] at hψ
  obtain ⟨hd0, -, hψ1⟩ := hψ
  have hψ1' : ContDiffOn ℝ (0 + 1) (deriv ψ) (Set.Ioo (-ε) ε) := by simpa using hψ1
  rw [contDiffOn_succ_iff_deriv_of_isOpen hopen] at hψ1'
  obtain ⟨hd1, -, hψ2⟩ := hψ1'
  have hc2 : ContinuousOn (deriv (deriv ψ)) (Set.Ioo (-ε) ε) := hψ2.continuousOn
  have hKS : Set.Icc (-(ε / 2)) (ε / 2) ⊆ Set.Ioo (-ε) ε :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc2.mono hKS)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by linarith, by linarith⟩)
  have hLip : ∀ u ∈ Set.Icc (-(ε / 2)) (ε / 2), ∀ v ∈ Set.Icc (-(ε / 2)) (ε / 2),
      |deriv ψ u - deriv ψ v| ≤ M * |u - v| := by
    intro u hu v hv
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv ψ)
      (fun t ht => (hd1 t (hKS ht)).differentiableAt (hopen.mem_nhds (hKS ht)))
      (fun t ht => hM t ht) (convex_Icc (-(ε / 2)) (ε / 2)) hv hu
    simpa [Real.norm_eq_abs] using this
  have hSD : ∀ x δ : ℝ, 0 < δ → x - δ ∈ Set.Icc (-(ε / 2)) (ε / 2) →
      x + δ ∈ Set.Icc (-(ε / 2)) (ε / 2) →
      |ψ (x + δ) + ψ (x - δ) - 2 * ψ x| ≤ 2 * M * δ ^ 2 := by
    intro x δ hδ hl hr
    have hxK : x ∈ Set.Icc (-(ε / 2)) (ε / 2) := ⟨by linarith [hl.1], by linarith [hr.2]⟩
    have hsub1 : Set.Icc x (x + δ) ⊆ Set.Ioo (-ε) ε :=
      fun t ht => hKS ⟨by linarith [hxK.1, ht.1], by linarith [hr.2, ht.2]⟩
    have hsub2 : Set.Icc (x - δ) x ⊆ Set.Ioo (-ε) ε :=
      fun t ht => hKS ⟨by linarith [hl.1, ht.1], by linarith [hxK.2, ht.2]⟩
    obtain ⟨c1, hc1, e1⟩ := exists_deriv_eq_slope ψ (by linarith : x < x + δ)
      (hd0.continuousOn.mono hsub1) (hd0.mono (Set.Ioo_subset_Icc_self.trans hsub1))
    obtain ⟨c2, hc2', e2⟩ := exists_deriv_eq_slope ψ (by linarith : x - δ < x)
      (hd0.continuousOn.mono hsub2) (hd0.mono (Set.Ioo_subset_Icc_self.trans hsub2))
    have w1 : x + δ - x = δ := by ring
    have w2 : x - (x - δ) = δ := by ring
    rw [w1] at e1
    rw [w2] at e2
    have e1' : ψ (x + δ) - ψ x = deriv ψ c1 * δ := by rw [e1]; field_simp
    have e2' : ψ x - ψ (x - δ) = deriv ψ c2 * δ := by rw [e2]; field_simp
    have hc1K : c1 ∈ Set.Icc (-(ε / 2)) (ε / 2) :=
      ⟨by linarith [hxK.1, hc1.1], by linarith [hr.2, hc1.2]⟩
    have hc2K : c2 ∈ Set.Icc (-(ε / 2)) (ε / 2) :=
      ⟨by linarith [hl.1, hc2'.1], by linarith [hxK.2, hc2'.2]⟩
    have hlip := hLip c1 hc1K c2 hc2K
    have hcc : |c1 - c2| ≤ 2 * δ := by
      rw [abs_le]; constructor <;> linarith [hc1.1, hc1.2, hc2'.1, hc2'.2]
    have e3 : ψ (x + δ) + ψ (x - δ) - 2 * ψ x = (deriv ψ c1 - deriv ψ c2) * δ := by
      linear_combination e1' - e2'
    rw [e3, abs_mul, abs_of_pos hδ]
    have h5 : |deriv ψ c1 - deriv ψ c2| ≤ M * (2 * δ) :=
      hlip.trans (mul_le_mul_of_nonneg_left hcc hM0)
    nlinarith [mul_le_mul_of_nonneg_right h5 hδ.le]
  have hbpos : ∀ t, 0 < t → 0 < bF t := by
    intro t ht; rw [bF_pos ht]; positivity
  have hne : ∀ t ∈ Set.Ioo 0 ε, ψ t ≠ 0 := by
    intro t ht h0
    have h := hsq t ⟨by linarith [ht.1], ht.2⟩
    rw [h0] at h
    nlinarith [hbpos t ht.1, sq_nonneg (aF t)]
  have hsign : ∀ u ∈ Set.Ioo 0 ε, ∀ v ∈ Set.Ioo 0 ε, 0 < ψ u * ψ v := by
    intro u hu v hv
    by_contra hneg
    push Not at hneg
    have hsub : Set.uIcc u v ⊆ Set.Ioo 0 ε := by
      intro t ht
      rcases Set.mem_uIcc.1 ht with h | h
      · exact ⟨by linarith [hu.1, hv.1, h.1], by linarith [hu.2, hv.2, h.2]⟩
      · exact ⟨by linarith [hu.1, hv.1, h.1], by linarith [hu.2, hv.2, h.2]⟩
    have hcont : ContinuousOn ψ (Set.uIcc u v) :=
      hd0.continuousOn.mono (fun t ht => ⟨by linarith [(hsub ht).1], (hsub ht).2⟩)
    have h0mem : (0 : ℝ) ∈ Set.uIcc (ψ u) (ψ v) := by
      rw [Set.mem_uIcc]
      rcases lt_or_gt_of_ne (hne u hu) with h1 | h1
      · have : 0 ≤ ψ v := by
          by_contra h; push Not at h; linarith [mul_pos_of_neg_of_neg h1 h]
        left; exact ⟨h1.le, this⟩
      · have : ψ v ≤ 0 := by
          by_contra h; push Not at h; linarith [mul_pos h1 h]
        right; exact ⟨this, h1.le⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hcont h0mem
    exact hne z (hsub hz) hz0
  have habs : ∀ u ∈ Set.Ioo 0 ε, ∀ v ∈ Set.Ioo 0 ε, ∀ w ∈ Set.Ioo 0 ε,
      |ψ u| + |ψ v| - 2 * |ψ w| ≤ |ψ u + ψ v - 2 * ψ w| := by
    intro u hu v hv w hw
    have s1 := hsign u hu w hw
    have s2 := hsign v hv w hw
    rcases lt_or_gt_of_ne (hne w hw) with h | h
    · have hu' : ψ u < 0 := by by_contra hh; push Not at hh; nlinarith
      have hv' : ψ v < 0 := by by_contra hh; push Not at hh; nlinarith
      rw [abs_of_neg hu', abs_of_neg hv', abs_of_neg h]
      linarith [neg_le_abs (ψ u + ψ v - 2 * ψ w)]
    · have hu' : 0 < ψ u := by by_contra hh; push Not at hh; nlinarith
      have hv' : 0 < ψ v := by by_contra hh; push Not at hh; nlinarith
      rw [abs_of_pos hu', abs_of_pos hv', abs_of_pos h]
      linarith [le_abs_self (ψ u + ψ v - 2 * ψ w)]
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max 27 (4 / ε)) (4 * (2 * M + 2)))
  have hk1 : (27 : ℝ) < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : 4 / ε < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : 4 * (2 * M + 2) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi4 : π ≤ 4 := Real.pi_le_four
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = k * π := ⟨_, rfl⟩
  have hkL : (k : ℝ) ≤ L := by rw [hL]; nlinarith
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have hsinL : Real.sin L = 0 := by rw [hL]; exact Real.sin_nat_mul_pi k
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact Real.exp_pos _
  have hexpL : L ^ 2 ≤ Real.exp L := by
    have h3 : Real.exp L = Real.exp (L / 3) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : L / 3 + 1 ≤ Real.exp (L / 3) := Real.add_one_le_exp _
    have h5 : (L / 3 + 1) ^ 3 ≤ Real.exp (L / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
    have h6 : L ^ 2 ≤ (L / 3 + 1) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ L - 27), sq_nonneg L]
    rw [h3]; linarith
  have hδL : L ^ 2 * δ ≤ 1 := by
    rw [hδ, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos L)]; exact hexpL
  have hLδ : L * δ ≤ 1 / 27 := by
    have : L * δ * 27 ≤ L * δ * L := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L⁻¹ := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hx]; positivity
  have hxL : x * L = 1 := by rw [hx]; exact inv_mul_cancel₀ hLne
  have hδx : δ ≤ x / 27 := by nlinarith
  have hLε : 4 < L * ε := by
    have := (div_lt_iff₀ hε).1 hk2
    nlinarith
  have hxε : 4 * x < ε := by nlinarith
  have hl : x - δ ∈ Set.Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hr : x + δ ∈ Set.Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have m1 : x - δ ∈ Set.Ioo 0 ε := ⟨by linarith, by linarith⟩
  have m2 : x ∈ Set.Ioo 0 ε := ⟨by linarith, by linarith⟩
  have m3 : x + δ ∈ Set.Ioo 0 ε := ⟨by linarith, by linarith⟩
  have hsd := hSD x δ hδpos hl hr
  have hab := habs (x + δ) m3 (x - δ) m1 x m2
  -- value at x
  have hxinv : x⁻¹ = L := by rw [hx, inv_inv]
  have hpx : |ψ x| ≤ δ ^ 2 := by
    have h := hsq x ⟨by linarith, m2.2⟩
    rw [aF_pos hxpos, bF_pos hxpos, hxinv, hsinL, ← hδ] at h
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [h]; ring_nf; exact le_refl _
  -- value at x + δ
  have h1ne : 1 + L * δ ≠ 0 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = L * (L * δ) / (1 + L * δ) := ⟨_, rfl⟩
  have hyinv : (x + δ)⁻¹ = L - w := by
    apply inv_eq_of_mul_eq_one_right
    rw [hw, hx]
    field_simp
    ring
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w ≤ 1 := by
    rw [hw]
    refine (div_le_self (by positivity) (by nlinarith)).trans ?_
    nlinarith
  have hw2 : L ^ 2 * δ / 2 ≤ w := by
    rw [hw]
    have e : L * (L * δ) = L ^ 2 * δ := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hsw : L ^ 2 * δ / 4 ≤ Real.sin w := by
    have h := Real.mul_le_sin hw0 (by linarith)
    have hpi : 1 / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hpi hw0]
  have hs2 : Real.sin (L - w) ^ 2 = Real.sin w ^ 2 := by
    have hc := Real.sin_sq_add_cos_sq L
    rw [hsinL] at hc
    rw [Real.sin_sub, hsinL]
    linear_combination (Real.sin w) ^ 2 * hc
  have hexp : δ ≤ Real.exp (-(L - w)) := by
    rw [hδ]; exact Real.exp_le_exp.2 (by linarith)
  have hpy : L ^ 2 * δ ^ 2 / 4 ≤ |ψ (x + δ)| := by
    have h := hsq (x + δ) ⟨by linarith [m3.1], m3.2⟩
    rw [aF_pos m3.1, bF_pos m3.1, hyinv, mul_pow, hs2] at h
    by_contra hlt
    push Not at hlt
    have h7 := mul_self_lt_mul_self (abs_nonneg _) hlt
    rw [abs_mul_abs_self] at h7
    have h8 : (L ^ 2 * δ / 4) ^ 2 ≤ Real.sin w ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsw 2
    have h9 : δ ^ 2 ≤ Real.exp (-(L - w)) ^ 2 := pow_le_pow_left₀ hδpos.le hexp 2
    have h10 : (L ^ 2 * δ / 4) ^ 2 * δ ^ 2 ≤ Real.sin w ^ 2 * Real.exp (-(L - w)) ^ 2 :=
      mul_le_mul h8 h9 (by positivity) (by positivity)
    have h11 : 0 ≤ (Real.exp (-(L - w)) ^ 2) ^ 2 := by positivity
    have h12 : (L ^ 2 * δ / 4) ^ 2 * δ ^ 2 = L ^ 2 * δ ^ 2 / 4 * (L ^ 2 * δ ^ 2 / 4) := by ring
    have h13 : ψ (x + δ) * ψ (x + δ) = ψ (x + δ) ^ 2 := by ring
    linarith
  have hfin : L ^ 2 / 4 * δ ^ 2 ≤ (2 * M + 2) * δ ^ 2 := by
    linarith [abs_nonneg (ψ (x - δ))]
  have hfin2 := le_of_mul_le_mul_right hfin (by positivity)
  have hLL : L ≤ L ^ 2 := by nlinarith
  linarith

theorem cos_eq (t θ0 θ1 : ℝ)
    (h : (AF t).charpoly = (X - C (Complex.exp (Complex.I * (θ0 : ℂ))))
      * (X - C (Complex.exp (Complex.I * (θ1 : ℂ))))) :
    Real.cos θ0 = cF t := by
  have hz := congrArg (Polynomial.eval (Complex.exp (Complex.I * (θ0 : ℂ)))) h
  rw [Matrix.charpoly_fin_two, AF_trace, AF_det] at hz
  have hzv : Complex.exp (Complex.I * (θ0 : ℂ))
      = (Real.cos θ0 : ℂ) + (Real.sin θ0 : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hz' : ((Real.cos θ0 : ℂ) + (Real.sin θ0 : ℂ) * Complex.I) ^ 2
      - ((2 * cF t : ℝ) : ℂ) * ((Real.cos θ0 : ℂ) + (Real.sin θ0 : ℂ) * Complex.I) + 1 = 0 := by
    rw [← hzv]; simpa using hz
  have hre : Real.cos θ0 * Real.cos θ0 - Real.sin θ0 * Real.sin θ0
      - 2 * cF t * Real.cos θ0 + 1 = 0 := by
    have h1 := congrArg Complex.re hz'
    simp [pow_two] at h1
    simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h1
    linarith
  have him : Real.cos θ0 * Real.sin θ0 + Real.sin θ0 * Real.cos θ0
      - 2 * cF t * Real.sin θ0 = 0 := by
    have h1 := congrArg Complex.im hz'
    simp [pow_two] at h1
    simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h1
    linarith
  have hCS := Real.cos_sq_add_sin_sq θ0
  linear_combination (Real.cos θ0 / 2) * hre + (Real.sin θ0 / 2) * him
    + (cF t - Real.cos θ0 / 2) * hCS

theorem final (ε : ℝ) (hε : 0 < ε) (θ : ℝ → ℝ)
    (hθ : ∀ m : ℕ, ContDiffOn ℝ m θ (Set.Ioo (-ε) ε))
    (hcos : ∀ t ∈ Set.Ioo (-ε) ε, Real.cos (θ t) = cF t) : False := by
  have hθ2 : ContDiffOn ℝ 2 θ (Set.Ioo (-ε) ε) := by exact_mod_cast hθ 2
  have hC2 : ∀ t ∈ Set.Ioo (-ε) ε, Real.cos (θ t / 2) ^ 2 * (1 + qF t) = 1 := by
    intro t ht
    have h2 := Real.cos_two_mul (θ t / 2)
    have e : 2 * (θ t / 2) = θ t := by ring
    rw [e] at h2
    have hcq : cF t * (1 + qF t) = 1 - qF t := div_mul_cancel₀ _ (qF_ne t)
    have hc := hcos t ht
    linear_combination (-(1 + qF t) / 2) * h2 + ((1 + qF t) / 2) * hc + (1 / 2) * hcq
  have hCne : ∀ t ∈ Set.Ioo (-ε) ε, Real.cos (θ t / 2) ≠ 0 := by
    intro t ht h0
    have h3 := hC2 t ht
    rw [h0] at h3
    norm_num at h3
  apply noRoot ε hε (fun t => Real.sin (θ t / 2) / Real.cos (θ t / 2))
  · exact (Real.contDiff_sin.comp_contDiffOn (hθ2.div_const 2)).div
      (Real.contDiff_cos.comp_contDiffOn (hθ2.div_const 2)) hCne
  · intro t ht
    have h1 := hC2 t ht
    have hsc := Real.sin_sq_add_cos_sq (θ t / 2)
    have hS2 : Real.sin (θ t / 2) ^ 2 * (1 + qF t) = qF t := by
      linear_combination (1 + qF t) * hsc - h1
    show (Real.sin (θ t / 2) / Real.cos (θ t / 2)) ^ 2 = qF t
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (hCne t ht))]
    have h4 : Real.sin (θ t / 2) ^ 2 * (1 + qF t)
        = qF t * Real.cos (θ t / 2) ^ 2 * (1 + qF t) := by
      linear_combination hS2 - qF t * h1
    exact mul_right_cancel₀ (qF_ne t) h4

end OMA.MO96308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96308.main) := by
  intro h
  obtain ⟨ε, hε, θ, hθ, hchar⟩ :=
    h 2 OMA.MO96308.AF OMA.MO96308.AF_smooth OMA.MO96308.AF_unitary 0
  simp only [zero_sub, zero_add] at hθ hchar
  refine OMA.MO96308.final ε hε (θ 0) (fun m => hθ 0 m) (fun t ht => ?_)
  have h1 := hchar t ht
  rw [Fin.prod_univ_two] at h1
  exact OMA.MO96308.cos_eq t (θ 0 t) (θ 1 t) h1
