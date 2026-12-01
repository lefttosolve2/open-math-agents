import OMAStatements.S_oeis_a084302

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have a : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa using ((continuous_sub_right (1 : ℂ)).tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      simpa using a.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
    rw [continuousAt_iff_punctured_nhds, show qz 1 = 0 by simp [qz]]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    rw [qz, if_neg hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs'), one_mul]
  · refine ((differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    simp [qz, hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ :=
  qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by simp

lemma Gz_cont : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div (continuous_iff_continuousAt.2 fun p =>
    (qz_cont _ (by rw [re_ge]; linarith [abs_nonneg p.1])).comp hc.continuousAt) hc fun p h => ?_
  have := re_ge p; rw [h] at this; simp at this; linarith [abs_nonneg p.1]

noncomputable def mu (k : ℕ) : ℝ := ArithmeticFunction.moebius k

lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu; exact_mod_cast @ArithmeticFunction.abs_moebius_le_one k

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
    unfold Mx; rw [sub_eq_iff_eq_add, add_comm, show Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega, sum_union]
    exact disjoint_left.2 fun k h1 h2 => by have := mem_Icc.1 h1; have := mem_Ioc.1 h2; omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  linarith [Nat.floor_le (hx.trans hxy), Nat.lt_floor_add_one x]

noncomputable def hh (u : ℝ) : ℝ := Mx (Real.exp u) * Real.exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  rw [hh, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right (Mx_abs (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by
  simp [hh, Mx, Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)]

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + Real.exp (-t) := by
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  rw [show hh t - hh u = (Mx (Real.exp t) - Mx (Real.exp u)) * Real.exp (-t) -
    Mx (Real.exp u) * (Real.exp (-u) - Real.exp (-t)) by unfold hh; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right (Mx_diff _ _ (Real.exp_pos u).le (Real.exp_le_exp.2 h)) hE.le
  have a2 := mul_le_mul_of_nonneg_right (Mx_abs _ (Real.exp_pos u).le) h3
  linarith [Real.add_one_le_exp (u - t),
    show (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) by
      rw [add_mul, sub_mul, e1, e3, one_mul],
    show Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) by rw [mul_sub, e2, e3]]

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hh_osc1 u t h
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 h)]
    linarith [hh_osc1 t u h, Real.exp_le_exp.2 (show -u ≤ -t by linarith)]

lemma hh_meas : Measurable hh :=
  ((measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, mu k)).comp
    (Nat.measurable_floor.comp Real.measurable_exp)).mul (by fun_prop)

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma laplace (σ w : ℝ) (hσ : 0 < σ) :
    𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hs1 : 1 < s.re := by rw [hs]; simp [hσ]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; norm_num at hs1
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(ArithmeticFunction.moebius k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => by rw [Complex.norm_intCast]; exact mu_abs k).trans
      (by rw [sum_const, Nat.card_Icc]; simp)
  have h1 := LSeries_eq_mul_integral' (fun n => (ArithmeticFunction.moebius n : ℂ)) zero_le_one hs1 hO
  have h2 := integral_comp_exp_Ioi
    (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)) * (t : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2; rw [LS s hs1, ← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul, show (∫ v : ℝ,
      Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ)) =
      ∫ v in Set.Ioi (0 : ℝ),
        Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) by
    rw [← integral_Ici_eq_integral_Ioi]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hh_neg v (by simpa using hv)]; simp).symm]
  have h4 (v : ℝ) : Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) *
        ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) = ((Mx (Real.exp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    rw [hM, Complex.cpow_def_of_ne_zero (mod_cast (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh; rw [smul_eq_mul, Complex.real_smul]; push_cast
    rw [show Complex.exp (-2 * π * v * w * Complex.I) * (↑(Mx (Real.exp v)) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        ↑(Mx (Real.exp v)) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) by
          rw [Complex.exp_add, Complex.exp_add]; ring,
      show Complex.exp (v : ℂ) * (↑(Mx (Real.exp v)) * Complex.exp (v * (-(s + 1)))) =
        ↑(Mx (Real.exp v)) * Complex.exp (v + v * (-(s + 1))) by rw [Complex.exp_add]; ring, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  unfold Gz; simp only [abs_of_pos hσ, ← hs]
  rw [qz, if_neg (fun h => by rw [h] at hs1; simp at hs1 : s ≠ 1), h1]; field_simp

lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have key (t : ℝ) : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz (0, w)) (-t) := by
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport hc.mul_left
    have hF (u : ℝ) : 𝓕 ψt u = 𝓕 ψ (u - t) := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w; simp only [hψt, smul_eq_mul]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hpos (σ : ℝ) (hσ : 0 < σ) :
        ∫ u : ℝ, ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      have hg : Integrable fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi
        refine (hi.integrable_indicator measurableSet_Ici).mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun u => ?_)
        show ‖hh u * Real.exp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs u)
        · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) =
          ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace σ _ hσ] at hflip
      rw [← hflip]; congr 1; funext u; ring
    have hKt : Integrable fun u => 𝓕 ψ (u - t) := hK.comp_sub_right t
    set sg : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp (n) : 0 < sg n := by simp only [hsg]; positivity
    have hsg1 (n) : sg n ≤ 1 := by simp only [hsg]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have L1 : Tendsto (fun n => ∫ u : ℝ, ((hh u * Real.exp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t))
        atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) :=
      tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖)
        (fun _ => (Complex.measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKt.aestronglyMeasurable)
        hKt.norm
        (fun n => Eventually.of_forall fun u => by
          rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          refine mul_le_of_le_one_left (norm_nonneg _) ?_
          by_cases hu : 0 ≤ u
          · exact mul_le_one₀ (hh_abs u) (Real.exp_pos _).le
              (Real.exp_le_one_iff.2 (by linarith [mul_nonneg (hsgp n).le hu]))
          · rw [hh_neg u (not_le.1 hu)]; simp)
        (Eventually.of_forall fun u => Tendsto.mul_const _ <| (Complex.continuous_ofReal.tendsto _).comp <| by
          simpa using ((hsg0.mul_const u).neg.rexp).const_mul (hh u))
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : ℝ) R)).exists_bound_of_continuousOn Gz_cont.continuousOn
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) :=
      tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C)
        (fun _ => (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable)
        (hψti.norm.mul_const C)
        (fun n => Eventually.of_forall fun w => by
          rw [norm_mul]
          by_cases hw : w ∈ tsupport ψ
          · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
          · simp [hψt, image_eq_zero_of_notMem_tsupport hw])
        (Eventually.of_forall fun w =>
          ((Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)).const_mul _)
    rw [tendsto_nhds_unique L1 (L2.congr fun n => (hpos _ (hsgp n)).symm), Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w; simp only [hψt, smul_eq_mul]; rw [mul_assoc]; congr 2; push_cast; ring
  simp only [key]
  exact (Real.zero_at_infty_fourier fun w : ℝ => ψ w * Gz (0, w)).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
  set φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφc : HasCompactSupport fun x : ℝ => ((φ x : ℝ) : ℂ) :=
    φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => ((φ x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by simp [hψ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := hKS ▸ (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable fun v : ℝ => |v| * ‖K v‖ := by
    simpa [hKS] using (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h; simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    exact hψ0 ▸ h
  set B0 := ∫ v, ‖K v‖
  set B1 := ∫ v, |v| * ‖K v‖
  have hB1n : 0 ≤ B1 := integral_nonneg fun _ => by positivity
  have hscale (L : ℝ) (hL : 0 < L) : Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hLne : (L : ℂ) ≠ 0 := mod_cast hL.ne'
    have hFL (u) : 𝓕 ψL u = L * K (L * u) := by
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div
        (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this; rw [← this]
      congr 1; funext w; simp only [hψL]; congr 3; push_cast; field_simp
    have hLs : HasCompactSupport ψL := by
      simpa [show ψL = ψ ∘ Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne') by funext w; simp [hψL, div_eq_mul_inv]] using
        hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
    have hLi : Integrable (𝓕 ψL) := (funext hFL : 𝓕 ψL = fun u => (L : ℂ) * K (L * u)) ▸ (hKi.comp_mul_left' hL.ne').const_mul _
    refine (smooth ψL (hψc.comp (by fun_prop)) hLs hLi).congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) L
    rw [abs_of_pos hL, Complex.real_smul, show ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) =
      L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x by
        rw [← integral_const_mul]; congr 1; funext x; rw [mul_div_cancel₀ _ hL.ne']; ring] at e
    rw [show ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) by
      rw [← integral_sub_right_eq_self (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring]
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  let L : ℝ := 8 * (B1 + 1) / ε + 1
  have hL : 0 < L := by positivity
  have hL2 : 2 * B1 / L < ε / 4 := by
    rw [div_lt_iff₀ hL, show ε / 4 * L = 2 * (B1 + 1) + ε / 4 by dsimp [L]; field_simp; ring]
    linarith only [hε, hB1n]
  have h1 : Tendsto (fun t : ℝ => ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖) atTop (𝓝 0) := by
    simpa using (hscale L hL).norm
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
    (h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  simp only [Function.comp_apply, dist_zero_right, Real.norm_eq_abs, abs_abs]
  have hhi : Integrable fun v : ℝ => (hh (t + v / L) : ℂ) * K v :=
    hKi.bdd_mul (c := 1) (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Complex.norm_real]; exact hh_abs _)
  set err := 2 * B1 / L
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ err + Real.exp (-t) * B0 := by
    rw [show (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v by rw [integral_const_mul, hKint, mul_one],
      ← integral_sub (hKi.const_mul _) hhi,
      show err + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) by
        rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; dsimp [err]; ring]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ho := hh_osc (t + v / L) t
    rw [show |t - (t + v / L)| = |v| / L by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]] at ho
    exact (mul_le_mul_of_nonneg_right ho (norm_nonneg (K v))).trans_eq (by ring)
  have h3 := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

theorem Mx_lim : Tendsto (fun x : ℝ => Mx x / x) atTop (𝓝 0) := by
  refine (hh_lim.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [Function.comp, hh, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

section Arith
open scoped ArithmeticFunction.sigma

lemma inner_sum (h : ℕ → ℝ) (N c : ℕ) (hc : 1 ≤ c) :
    ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j :=
  sum_nbij' (· / c) (c * ·)
    (fun _ hn => let ⟨h1, h2⟩ := mem_filter.1 hn; let ⟨h3, h4⟩ := mem_Icc.1 h1
      mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩)
    (fun j hj => let ⟨h3, h4⟩ := mem_Icc.1 hj
      mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4⟩, dvd_mul_right c j⟩)
    (fun _ hn => Nat.mul_div_cancel' (mem_filter.1 hn).2)
    (fun j _ => Nat.mul_div_cancel_left j hc)
    fun _ _ => rfl

lemma pow_sum (e : ℕ) (w h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m => m ^ e ∣ n), w m * h (n / m ^ e) =
      ∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j := by
  simp only [sum_filter]; rw [sum_comm]
  exact sum_congr rfl fun m hm => by
    rw [← sum_filter, ← mul_sum, inner_sum h N (m ^ e) (Nat.one_le_pow _ _ (mem_Icc.1 hm).1)]

lemma div_lim (c : ℕ) (hc : 1 ≤ c) : Tendsto (fun N : ℕ => ((N / c : ℕ) : ℝ) / N) atTop (𝓝 (1 / c)) := by
  have hc0 : (0 : ℝ) < c := mod_cast hc
  refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / c) (by positivity)).comp tendsto_natCast_atTop_atTop).congr
    fun N => by simp only [Function.comp]; rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

lemma pow_lim (e : ℕ) (he : 2 ≤ e) (w h : ℕ → ℝ) (hw : ∀ m, |w m| ≤ 1) (hh : ∀ m, |h m| ≤ 1) (c : ℝ)
    (hc : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, h j) / K) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j) / N) atTop
      (𝓝 (∑' m : ℕ, w (m + 1) * (c / ((m + 1 : ℕ) : ℝ) ^ e))) := by
  set H : ℕ → ℝ := fun K => ∑ j ∈ Icc 1 K, h j with hH
  have hHb (K) : |H K| ≤ K :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hh k).trans (by rw [sum_const, Nat.card_Icc]; simp))
  have e1 (N : ℕ) : (∑ m ∈ Icc 1 N, w m * H (N / m ^ e)) / N =
      ∑' m : ℕ, if m < N then w (m + 1) * (H (N / (m + 1) ^ e) / N) else 0 := by
    rw [tsum_eq_sum (s := range N) fun m hm => if_neg (by simpa using hm), sum_div,
      show Icc 1 N = (range N).map ⟨(· + 1), add_left_injective 1⟩ by
        ext k; simp only [mem_Icc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ => by omega⟩, sum_map]
    exact sum_congr rfl fun m hm => by rw [if_pos (mem_range.1 hm)]; simp only [Function.Embedding.coeFn_mk]; ring
  refine (tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ e)
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega))) (fun m => ?_)
    (Eventually.of_forall fun N m => ?_)).congr fun N => (e1 N).symm
  · have hp : 1 ≤ (m + 1) ^ e := Nat.one_le_pow _ _ (by omega)
    have hdiv : Tendsto (fun N : ℕ => N / (m + 1) ^ e) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
    have h2 := ((hc.comp hdiv).mul (div_lim ((m + 1) ^ e) hp)).const_mul (w (m + 1))
    rw [mul_one_div, Nat.cast_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop m, hdiv.eventually_gt_atTop 0] with N h3 h4
    rw [if_pos h3]; have : ((N / (m + 1) ^ e : ℕ) : ℝ) ≠ 0 := mod_cast h4.ne'
    simp only [Function.comp, hH]; field_simp
  · split_ifs with h1
    · have hN : (0 : ℝ) < N := mod_cast (by omega : 0 < N)
      have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ e := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hN]
      refine (mul_le_of_le_one_left (by positivity) (hw _)).trans ?_
      rw [div_le_div_iff₀ hN hp, one_mul]
      exact (mul_le_mul_of_nonneg_right (hHb _) hp.le).trans (mod_cast Nat.div_mul_le_self N ((m + 1) ^ e))
    · rw [norm_zero]; positivity

open scoped Classical in
noncomputable def sf (n : ℕ) : ℝ := if Squarefree n then 1 else 0

lemma sf_abs (n : ℕ) : |sf n| ≤ 1 := by unfold sf; split_ifs <;> simp

lemma sq_dvd (b s q : ℕ) (hs : 0 < s) (hq : Squarefree q) (hd : b ^ 2 ∣ s ^ 2 * q) : b ∣ s := by
  set g := Nat.gcd b s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right b hs
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
  rw [← hg] at hb' hs'
  have hcop : Nat.Coprime b' s' := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := s) hg0
    rwa [← hg, hb', hs', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  rw [hb', hs', mul_pow, mul_pow, mul_assoc] at hd
  have h2 : b' ^ 2 ∣ q := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hg0 2) hd)
  rw [hb', Nat.isUnit_iff.1 (hq b' (by rwa [← sq])), mul_one]; exact hg ▸ Nat.gcd_dvd_right b s

lemma mu_divisors (n : ℕ) (_hn : 0 < n) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  unfold mu; exact_mod_cast h

lemma sf_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    sf n = ∑ m ∈ (Icc 1 N).filter (fun m => m ^ 2 ∣ n), mu m * (1 : ℝ) := by
  obtain ⟨q, s, _, hs0, hqs, hq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Icc 1 N).filter (fun m => m ^ 2 ∣ n) = s.divisors := by
    ext m; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨_, h2⟩ => ⟨sq_dvd m s q hs0 hq (hqs ▸ h2), hs0.ne'⟩, fun ⟨h1, _⟩ => ?_⟩
    have h2 : m ^ 2 ∣ n := hqs ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) q
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hs0, by nlinarith [Nat.le_of_dvd hn h2]⟩, h2⟩
  simp only [mul_one]; rw [hset, mu_divisors s hs0]; unfold sf
  by_cases h : s = 1
  · rw [if_pos h, if_pos (by rw [← hqs, h]; simpa using hq)]
  · rw [if_neg h, if_neg fun hsq => h (Nat.isUnit_iff.1 (hsq s (by rw [← hqs, ← sq]; exact dvd_mul_right _ _)))]

lemma mu_tsum : ∑' m : ℕ, mu (m + 1) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) = 6 / π ^ 2 := by
  have h := LS 2 (by norm_num)
  rw [riemannZeta_two] at h
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  unfold LSeries at h; rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add] at h
  have e (m : ℕ) : LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 (m + 1) =
      ((mu (m + 1) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), Complex.cpow_ofNat]; unfold mu; push_cast; ring
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  exact_mod_cast (show ((∑' m : ℕ, mu (m + 1) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) by
    rw [h]; push_cast; rw [inv_div])

lemma sf_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, sf j) / K) atTop (𝓝 (6 / π ^ 2)) := by
  have h1 : Tendsto (fun K : ℕ => (∑ _ ∈ Icc 1 K, (1 : ℝ)) / K) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K : ℝ) ≠ 0 := by positivity
    rw [sum_const, Nat.card_Icc]; simp [this]
  have h := pow_lim 2 le_rfl mu (fun _ => 1) mu_abs (fun _ => by simp) 1 h1
  rw [mu_tsum] at h
  exact h.congr fun N => by
    rw [← pow_sum 2 mu (fun _ => 1) N]; congr 1
    exact sum_congr rfl fun n hn => (sf_eq n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2).symm

lemma mu_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, mu j) / K) atTop (𝓝 0) :=
  (Mx_lim.comp tendsto_natCast_atTop_atTop).congr fun K => by simp [Function.comp, Mx]

def chi (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi; rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize a % 3 = x at *; generalize b % 3 = y at *
  interval_cases x <;> interval_cases y <;> decide

noncomputable def fA : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else chi (σ 0 n), by simp⟩

open scoped Classical in
noncomputable def Cb : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0, by simp⟩

lemma fA_apply (n : ℕ) (hn : n ≠ 0) : fA n = chi n.divisors.card := by
  show (if n = 0 then 0 else chi (σ 0 n)) = _; rw [if_neg hn, ArithmeticFunction.sigma_zero_apply]

lemma fA_mult : fA.IsMultiplicative :=
  ⟨by rw [fA_apply 1 one_ne_zero]; simp [chi], fun {m n} hmn => by
    by_cases hm : m = 0; · subst hm; simp
    by_cases hn : n = 0; · subst hn; simp
    show (if m * n = 0 then 0 else chi (σ 0 (m * n))) =
      (if m = 0 then 0 else chi (σ 0 m)) * (if n = 0 then 0 else chi (σ 0 n))
    rw [if_neg hm, if_neg hn, if_neg (Nat.mul_ne_zero hm hn),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hmn, chi_mul]⟩

lemma Cb_apply (n : ℕ) [Decidable (n ≠ 0 ∧ ∃ c, c ^ 3 = n)] :
    Cb n = if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0 := by unfold Cb; simp only [ArithmeticFunction.coe_mk]; congr

lemma Cb_mult : Cb.IsMultiplicative := by
  classical
  refine ⟨by rw [Cb_apply, if_pos ⟨one_ne_zero, 1, by norm_num⟩], fun {m n} hmn => ?_⟩
  rw [Cb_apply, Cb_apply, Cb_apply]
  have hc {a b : ℕ} (hab : a.Coprime b) : (∃ c, c ^ 3 = a * b) → ∃ c, c ^ 3 = a := fun ⟨c, hc⟩ =>
    let ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (a := a) (b := b) (c := c) (k := 3)
      (by rw [show gcd a b = Nat.gcd a b from rfl, hab]; exact isUnit_one) hc.symm
    ⟨d, hd.symm⟩
  by_cases hm : m = 0; · simp [hm]
  by_cases hn : n = 0; · simp [hn]
  by_cases h1 : ∃ c, c ^ 3 = m
  · by_cases h2 : ∃ c, c ^ 3 = n
    · have ⟨a, ha⟩ := h1; have ⟨b, hb⟩ := h2
      rw [if_pos ⟨Nat.mul_ne_zero hm hn, a * b, by rw [mul_pow, ha, hb]⟩, if_pos ⟨hm, h1⟩, if_pos ⟨hn, h2⟩]; norm_num
    · rw [if_neg fun h => h2 (hc hmn.symm (mul_comm m n ▸ h.2)), if_neg (c := n ≠ 0 ∧ ∃ c, c ^ 3 = n) fun h => h2 h.2, mul_zero]
  · rw [if_neg fun h => h1 (hc hmn h.2), if_neg fun h => h1 h.2, zero_mul]

lemma Cb_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : Cb (p ^ i) = if 3 ∣ i then 1 else 0 := by
  classical
  rw [Cb_apply]
  by_cases he : 3 ∣ i
  · obtain ⟨j, hj⟩ := he
    rw [if_pos ⟨pow_ne_zero _ hp.ne_zero, p ^ j, by rw [hj, ← pow_mul, mul_comm]⟩, if_pos ⟨j, hj⟩]
  · rw [if_neg, if_neg he]
    rintro ⟨_, c, hc⟩
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hc ▸ dvd_pow_self c (by norm_num))
    rw [← pow_mul] at hc; have := Nat.pow_right_injective hp.two_le hc; exact he ⟨j, by omega⟩

lemma conv_pp (h : ArithmeticFunction ℤ) (h1 : h 1 = 1) (a : ℤ) (ha : ∀ p : ℕ, p.Prime → h p = a)
    (h0 : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Cb * h) (p ^ k) = (if 3 ∣ k then 1 else 0) + a * (if 1 ≤ k ∧ 3 ∣ k - 1 then 1 else 0) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b => Cb a * h b,
    Nat.sum_divisors_prime_pow hp, sum_congr rfl fun i hi => by
      rw [Cb_pp hp, Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]]
  cases k with
  | zero => rw [sum_range_one]; simp [h1]
  | succ k =>
    rw [sum_range_succ, sum_range_succ, sum_eq_zero fun i hi => by
      rw [h0 p _ hp (by have := mem_range.1 hi; omega), mul_zero], zero_add,
      Nat.sub_self, pow_zero, h1, show k + 1 - k = 1 by omega, pow_one, ha p hp, Nat.add_sub_cancel,
      if_congr (show (1 ≤ k + 1 ∧ 3 ∣ k) ↔ 3 ∣ k from ⟨And.right, fun h => ⟨by omega, h⟩⟩) rfl rfl]
    ring

lemma fA_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : fA (p ^ k) = chi (k + 1) := by
  rw [fA_apply _ (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp, card_map, card_range]

lemma f_eq : fA = Cb * ArithmeticFunction.moebius := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ fA_mult _
    (Cb_mult.mul ArithmeticFunction.isMultiplicative_moebius)]
  intro p k hp
  rw [conv_pp ArithmeticFunction.moebius (by simp) (-1) (fun _ => ArithmeticFunction.moebius_apply_prime)
    (fun p k hp hk => by rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]) hp, fA_pp hp]
  unfold chi; split_ifs <;> omega

noncomputable def mu2 : ArithmeticFunction ℤ :=
  ArithmeticFunction.pmul ArithmeticFunction.moebius ArithmeticFunction.moebius

lemma g_eq : ArithmeticFunction.pmul fA fA = Cb * mu2 := by
  have hm2 : mu2.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.pmul ArithmeticFunction.isMultiplicative_moebius
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (fA_mult.pmul fA_mult) _ (Cb_mult.mul hm2)]
  intro p k hp
  rw [conv_pp mu2 (by simp [mu2, ArithmeticFunction.pmul_apply]) 1
    (fun p hp => by simp [mu2, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime hp])
    (fun p k hp hk => by rw [mu2, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]; rfl) hp,
    ArithmeticFunction.pmul_apply, fA_pp hp]
  unfold chi; split_ifs <;> omega

lemma mu2_sf (n : ℕ) : (mu2 n : ℝ) = sf n := by
  unfold mu2 sf; rw [ArithmeticFunction.pmul_apply]; split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]; norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

lemma conv_cube (h : ArithmeticFunction ℤ) (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ((Cb * h) n : ℝ) = ∑ m ∈ (Icc 1 N).filter (fun m => m ^ 3 ∣ n), (1 : ℝ) * (h (n / m ^ 3) : ℝ) := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b => Cb a * h b]; push_cast
  have hsub : ((Icc 1 N).filter (fun m => m ^ 3 ∣ n)).image (· ^ 3) ⊆ n.divisors := fun d hd => by
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hd; exact Nat.mem_divisors.2 ⟨(mem_filter.1 hm).2, by omega⟩
  rw [← sum_subset hsub]
  · rw [sum_image fun a _ b _ hab => Nat.pow_left_injective (by norm_num : 3 ≠ 0) hab]
    exact sum_congr rfl fun m hm => by
      have := (mem_Icc.1 (mem_filter.1 hm).1).1; rw [Cb_apply, if_pos ⟨by positivity, m, rfl⟩]; norm_num
  · intro d hd hnd
    rw [Cb_apply, if_neg]; · norm_num
    rintro ⟨h0, c, rfl⟩
    exact hnd (mem_image.2 ⟨c, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => h0 (by simp [h]),
      by have := Nat.le_of_dvd hn (Nat.mem_divisors.1 hd).1; have := Nat.le_self_pow (by norm_num : 3 ≠ 0) c; omega⟩,
      (Nat.mem_divisors.1 hd).1⟩, rfl⟩)

noncomputable def z3 : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3

lemma f_lim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (fA n : ℝ)) / N) atTop (𝓝 0) := by
  have h := pow_lim 3 (by norm_num) (fun _ => 1) mu (fun _ => by simp) mu_abs 0 mu_lim
  simp only [zero_div, mul_zero, tsum_zero] at h
  exact h.congr fun N => by
    rw [← pow_sum 3 (fun _ => 1) mu N]; congr 1
    exact sum_congr rfl fun n hn => by rw [f_eq, conv_cube _ n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]; rfl

lemma g_lim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (fA n : ℝ) ^ 2) / N) atTop (𝓝 (6 / π ^ 2 * z3)) := by
  have h := pow_lim 3 (by norm_num) (fun _ => 1) sf (fun _ => by simp) sf_abs _ sf_lim
  rw [show ∑' m : ℕ, (1 : ℝ) * (6 / π ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 3) = 6 / π ^ 2 * z3 by
    unfold z3; rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring] at h
  exact h.congr fun N => by
    rw [← pow_sum 3 (fun _ => 1) sf N]; congr 1
    refine sum_congr rfl fun n hn => ?_
    rw [show (fA n : ℝ) ^ 2 = ((ArithmeticFunction.pmul fA fA n : ℤ) : ℝ) by rw [ArithmeticFunction.pmul_apply]; push_cast; ring,
      g_eq, conv_cube _ n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]
    exact sum_congr rfl fun _ _ => by rw [mu2_sf]

end Arith

lemma odd_sq (n : ℕ) (hn : n ≠ 0) (h : n.divisors.card % 2 = 1) : ∃ s, s ^ 2 = n := by
  by_contra hcon; push Not at hcon
  have h0 : ∑ _d ∈ n.divisors, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun d _ => n / d) (fun _ _ => by decide)
      (fun d hd _ he => hcon d (by calc d ^ 2 = d * d := sq d
        _ = d * (n / d) := by rw [he]
        _ = n := Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1))
      (fun d hd => Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1, hn⟩)
      fun d hd => Nat.div_div_self (Nat.mem_divisors.1 hd).1 hn
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0; omega

open scoped Classical in
lemma sq_small : Tendsto (fun N : ℕ => (((Icc 1 N).filter fun n => ∃ s, s ^ 2 = n).card : ℝ) / N) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun N : ℕ => 1 / Real.sqrt N) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := mod_cast hN
  have hq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsub : (Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n) ⊆ (Icc 1 (Nat.sqrt N)).image (· ^ 2) := fun n hn => by
    obtain ⟨h1, s, rfl⟩ := mem_filter.1 hn; obtain ⟨h2, h3⟩ := mem_Icc.1 h1
    exact mem_image.2 ⟨s, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h2, Nat.le_sqrt'.2 h3⟩, rfl⟩
  have hc : ((Icc 1 N).filter fun n => ∃ s, s ^ 2 = n).card ≤ Nat.sqrt N := by
    simpa using (card_le_card hsub).trans card_image_le
  have h3 : (((Icc 1 N).filter fun n => ∃ s, s ^ 2 = n).card : ℝ) ≤ Real.sqrt N :=
    (mod_cast hc : _ ≤ (Nat.sqrt N : ℝ)).trans Real.nat_sqrt_le_real_sqrt
  rw [div_le_div_iff₀ hN0 hq]; nlinarith [Real.mul_self_sqrt hN0.le]

end PNT

open PNT Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a084302.main := by
  classical
  have h := (g_lim.const_mul 3).add f_lim
  have hz2 : OMA.S_oeis_a084302.zeta 2 = Real.pi ^ 2 / 6 := by
    unfold OMA.S_oeis_a084302.zeta
    have h1 := hasSum_zeta_two.summable.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h1; rw [h1]; norm_num
  rw [show (3 : ℝ) * (6 / Real.pi ^ 2 * z3) + 0 = 3 * OMA.S_oeis_a084302.zeta 3 / OMA.S_oeis_a084302.zeta 2 by
    rw [hz2]; show (3 : ℝ) * (6 / Real.pi ^ 2 * z3) + 0 = 3 * z3 / (Real.pi ^ 2 / 6)
    have := Real.pi_pos; field_simp; ring] at h
  have hd : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (OMA.S_oeis_a084302.a n : ℝ)) / N -
      (3 * ((∑ n ∈ Finset.Icc 1 N, (fA n : ℝ) ^ 2) / N) + (∑ n ∈ Finset.Icc 1 N, (fA n : ℝ)) / N)) atTop (𝓝 0) := by
    have hb : Tendsto (fun N : ℕ => 10 * ((((Finset.Icc 1 N).filter fun n => ∃ s, s ^ 2 = n).card : ℝ) / N)) atTop (𝓝 0) := by
      simpa using sq_small.const_mul 10
    refine squeeze_zero_norm (fun N => ?_) hb
    rw [show (∑ n ∈ Finset.Icc 1 N, (OMA.S_oeis_a084302.a n : ℝ)) / N -
        (3 * ((∑ n ∈ Finset.Icc 1 N, (fA n : ℝ) ^ 2) / N) + (∑ n ∈ Finset.Icc 1 N, (fA n : ℝ)) / N) =
        (∑ n ∈ Finset.Icc 1 N, ((OMA.S_oeis_a084302.a n : ℝ) - (3 * (fA n : ℝ) ^ 2 + fA n))) / N by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring,
      norm_div, Real.norm_natCast, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg N)
    refine (Finset.sum_le_sum fun n hn => (?_ : _ ≤ if ∃ s, s ^ 2 = n then (10 : ℝ) else 0)).trans_eq ?_
    · have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      rw [fA_apply n hn0]; unfold OMA.S_oeis_a084302.a chi
      have h6 : n.divisors.card % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have hsq := odd_sq n hn0
      rw [show n.divisors.card % 2 = n.divisors.card % 6 % 2 by omega] at hsq
      rw [show n.divisors.card % 3 = n.divisors.card % 6 % 3 by omega]
      generalize n.divisors.card % 6 = x at *
      by_cases hs : ∃ s, s ^ 2 = n
      · rw [if_pos hs]; interval_cases x <;> norm_num
      · rw [if_neg hs]
        interval_cases x <;> first | (norm_num; done) | exact absurd (hsq (by decide)) hs
    · rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have hfin := hd.add h; rw [zero_add] at hfin
  exact hfin.congr fun _ => by ring
