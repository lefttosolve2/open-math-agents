import OMAStatements.S_oeis_a097945
import Mathlib

namespace A097945
open Finset Filter MeasureTheory ArithmeticFunction Real
open Set (Ici Ioi indicator indicator_of_mem indicator_of_notMem indicator_nonneg)
open Complex (I)
open scoped Topology Real FourierTransform

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 1 else ((s - 1) * riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    rw [continuousAt_iff_punctured_nhds, show qz 1 = 1 by simp [qz]]
    exact (by simpa using riemannZeta_residue_one.inv₀ one_ne_zero :
      Tendsto (fun z : ℂ => ((z - 1) * riemannZeta z)⁻¹) (𝓝[≠] 1) (𝓝 1)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz; simp [qz, show z ≠ 1 from hz])
  · exact (((continuousAt_id.sub continuousAt_const).mul
      (differentiableAt_riemannZeta h).continuousAt).inv₀
      (mul_ne_zero (sub_ne_zero.2 h) (riemannZeta_ne_zero_of_one_le_re hs))).congr
      (by filter_upwards [isOpen_ne.mem_nhds h] with z hz; simp [qz, hz])

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * I * p.2)

lemma Gz_cont : Continuous Gz :=
  continuous_iff_continuousAt.2 fun _ => (qz_cont _ (by simp [abs_nonneg])).comp (by fun_prop)

noncomputable def mu (k : ℕ) : ℝ := (moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by unfold mu; exact_mod_cast abs_moebius_le_one (n := k)
noncomputable def mm (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, mu n / n

lemma conv_sum (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
    ∑ d ∈ Icc 1 N, f d * ∑ k ∈ Icc 1 (N / d), g k := by
  simp_rw [mul_sum]
  rw [← sum_sigma (f := fun p : Σ _ : ℕ, ℕ => f p.2 * g (p.1 / p.2)),
    ← sum_sigma (f := fun p : Σ _ : ℕ, ℕ => f p.1 * g p.2)]
  refine sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨n, d⟩ h; simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    have hd := Nat.pos_of_dvd_of_pos h.2.1 h.1.1
    exact ⟨⟨hd, (Nat.le_of_dvd h.1.1 h.2.1).trans h.1.2⟩,
      Nat.div_pos (Nat.le_of_dvd h.1.1 h.2.1) hd, Nat.div_le_div_right h.1.2⟩
  · rintro ⟨d, k⟩ h; simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    have hdk := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hdk, mul_comm d k ▸ (Nat.le_div_iff_mul_le h.1.1).1 h.2.2⟩, dvd_mul_right d k, hdk.ne'⟩
  · rintro ⟨n, d⟩ h; simp [Nat.mul_div_cancel' (Nat.mem_divisors.1 (mem_sigma.1 h).2).1]
  · rintro ⟨d, k⟩ h; simp [Nat.mul_div_cancel_left k (mem_Icc.1 (mem_sigma.1 h).1).1]

lemma mm_bd (N : ℕ) : |mm N| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [mm]
  have hfl : ∑ d ∈ Icc 1 N, mu d * ((N / d : ℕ) : ℝ) = 1 := by
    have h := conv_sum mu (fun _ => 1) N
    rw [sum_congr rfl (g := fun n => if n = 1 then (1 : ℝ) else 0) fun n _ => by
      have e := congrArg (fun f : ArithmeticFunction ℤ => f n) coe_zeta_mul_moebius
      simp only [coe_zeta_mul_apply, one_apply] at e; simp only [mul_one, mu]; exact_mod_cast e,
      sum_ite_eq', if_pos (mem_Icc.2 ⟨le_rfl, hN⟩)] at h
    simpa [Nat.card_Icc] using h.symm
  have hsum : |(N : ℝ) * mm N - 1| ≤ N := by
    rw [show (N : ℝ) * mm N - 1 = ∑ d ∈ Icc 1 N, mu d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) by
      simp_rw [mul_sub, sum_sub_distrib, hfl, mm, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun d hd => ?_).trans
      (by rw [sum_const, Nat.card_Icc]; simp))
    have hd1 := (mem_Icc.1 hd).1
    have f1 : 0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) := sub_nonneg.2 Nat.cast_div_le
    rw [abs_mul, abs_of_nonneg f1]
    refine mul_le_one₀ (mu_abs d) f1 ?_
    have : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := N) hd1
    rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hd1)]; linarith
  have h1 := (abs_sub_abs_le_abs_sub ((N : ℝ) * mm N) 1).trans hsum
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_one, abs_mul, abs_of_pos (by linarith)] at h1
  nlinarith [abs_nonneg (mm N)]

noncomputable def hh (u : ℝ) : ℝ := mm ⌊exp u⌋₊
lemma hh_abs (u : ℝ) : |hh u| ≤ 2 := mm_bd _
lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by simp [hh, mm, Nat.floor_eq_zero.2 (exp_lt_one_iff.2 hu)]
lemma hh_meas : Measurable hh := (measurable_from_top (f := mm)).comp (Nat.measurable_floor.comp measurable_exp)

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) (h2 : t - u ≤ 1 / 2) : |hh t - hh u| ≤ 2 * (t - u) + 2 * exp (-t) := by
  have hf : ⌊exp u⌋₊ ≤ ⌊exp t⌋₊ := Nat.floor_le_floor (exp_le_exp.2 h)
  have hsum : |hh t - hh u| ≤ (exp t - exp u + 1) * exp (-u) := by
    rw [show hh t - hh u = ∑ k ∈ Ioc ⌊exp u⌋₊ ⌊exp t⌋₊, mu k / k by
      rw [hh, hh, mm, mm, sub_eq_iff_eq_add, add_comm,
        ← sum_union (disjoint_left.2 fun k h1 h2 => by simp at h1 h2; omega)]
      congr 1; ext k; simp; omega]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => exp (-u)) fun k hk => ?_).trans ?_)
    · have hku : exp u < k := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (mem_Ioc.1 hk).1)
      rw [abs_div, abs_of_pos ((exp_pos u).trans hku), exp_neg, ← one_div]
      exact div_le_div₀ zero_le_one (mu_abs k) (exp_pos u) hku.le
    · rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hf]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (exp_pos t).le, Nat.lt_floor_add_one (exp u)])
        (exp_pos _).le
  have he4 : (1 - (t - u)) * exp (t - u) ≤ 1 := by
    simpa [← exp_add, sub_eq_add_neg, add_comm] using
      mul_le_mul_of_nonneg_right (add_one_le_exp (u - t)) (exp_pos (t - u)).le
  have : (exp t - exp u + 1) * exp (-u) = exp (t - u) - 1 + exp (t - u) * exp (-t) := by
    rw [add_mul, sub_mul, one_mul, ← exp_add, ← exp_add, ← exp_add]; simp [sub_eq_add_neg]
  nlinarith [exp_pos (t - u), exp_pos (-t)]

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 8 * |t - u| + 2 * exp (-t) := by
  by_cases h : |t - u| ≤ 1 / 2
  · rcases le_total u t with hut | htu
    · rw [abs_of_nonneg (sub_nonneg.2 hut)] at h ⊢; linarith [hh_osc1 u t hut h]
    · rw [abs_of_nonpos (sub_nonpos.2 htu)] at h ⊢
      have := hh_osc1 t u htu (by linarith); rw [abs_sub_comm] at this
      linarith [exp_le_exp.2 (show -u ≤ -t by linarith)]
  · linarith [abs_sub (hh t) (hh u), hh_abs t, hh_abs u, exp_pos (-t)]

lemma laplace (σ w : ℝ) (hσ : 0 < σ) :
    𝓕 (fun u : ℝ => ((hh u * exp (-σ * u) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := σ + 2 * π * I * w with hs
  have hre : s.re = σ := by simp [hs]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
  have hs1 : 1 < (s + 1).re := by simp [hre, hσ]
  let g : ℕ → ℝ → ℂ := fun n =>
    if n = 0 then 0 else indicator (Ici (Real.log n)) fun u => (moebius n : ℂ) / n * Complex.exp (-s * u)
  have hmeas : ∀ n, AEStronglyMeasurable (g n) volume := fun n => by
    dsimp only [g]; split_ifs
    · exact aestronglyMeasurable_zero
    · exact (by fun_prop : Continuous _).aestronglyMeasurable.indicator measurableSet_Ici
  have hnorm : ∑' n, ∫⁻ u, ‖g n u‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum fun n => ?_).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_nat_rpow.2 (by linarith : -(1 + σ) < -1)).mul_left (1 / σ))).symm)
    rcases eq_or_ne n 0 with rfl | hn; · simp [g]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hion : IntegrableOn (fun u => (1 / (n : ℝ)) * exp (-σ * u)) (Ici (Real.log n)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) _).const_mul _
    rw [← show ∫ u in Ioi (Real.log n), (1 / (n : ℝ)) * exp (-σ * u) = (1 / σ) * (n : ℝ) ^ (-(1 + σ)) by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hσ), rpow_def_of_pos hn0,
          show Real.log n * -(1 + σ) = -Real.log n + -σ * Real.log n by ring, exp_add, exp_neg, exp_log hn0]; ring,
      ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici,
      ofReal_integral_eq_lintegral_ofReal (hion.integrable_indicator measurableSet_Ici)
        (.of_forall fun _ => indicator_nonneg (fun _ _ => by positivity) _)]
    refine lintegral_mono fun u => ?_
    simp only [g, if_neg hn]
    by_cases hu : u ∈ Ici (Real.log n)
    · rw [indicator_of_mem hu, indicator_of_mem hu, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_exp,
        show (-s * u).re = -σ * u by simp [hre]]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mu_abs n) hn0.le) (exp_pos _).le
    · simp [hu]
  have hpoint : ∀ u : ℝ, ∑' n, g n u =
      Complex.exp (((-2 * π * u * w : ℝ) : ℂ) * I) • ((hh u * exp (-σ * u) : ℝ) : ℂ) := fun u => by
    rw [tsum_eq_sum (s := Icc 1 ⌊exp u⌋₊) fun n hn => by
      dsimp only [g]; split_ifs with h0; · rfl
      apply indicator_of_notMem; simp only [Set.mem_Ici, not_le]
      have hlt : ⌊exp u⌋₊ < n := by simp only [mem_Icc, not_and_or, not_le] at hn; omega
      exact (lt_log_iff_exp_lt (Nat.cast_pos.2 (Nat.pos_of_ne_zero h0))).2
        ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt)),
      sum_congr rfl (g := fun n => (moebius n : ℂ) / n * Complex.exp (-s * u)) fun n hn => by
        have hn1 := (mem_Icc.1 hn).1
        simp only [g, if_neg (by omega : n ≠ 0), indicator_of_mem (Set.mem_Ici.2 ((log_le_iff_le_exp
          (by exact_mod_cast hn1)).2 ((Nat.cast_le.2 (mem_Icc.1 hn).2).trans (Nat.floor_le (exp_pos u).le))))],
      ← sum_mul, smul_eq_mul, show ∑ n ∈ Icc 1 ⌊exp u⌋₊, (moebius n : ℂ) / n = ((hh u : ℝ) : ℂ) by simp [hh, mm, mu]]
    push_cast; rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, hs]; congr 2; ring
  have hint : ∀ n, ∫ u, g n u = s⁻¹ * LSeries.term (fun n => (moebius n : ℂ)) (s + 1) n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn; · simp [g]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [g, if_neg hn, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, LSeries.term_of_ne_zero hn]
    rw [integral_exp_mul_complex_Ioi (by simp [hre, hσ]), Complex.cpow_add s 1 hnc, Complex.cpow_one,
      Complex.cpow_def_of_ne_zero hnc, Complex.ofReal_log hn0.le, Complex.ofReal_natCast,
      show -s * Complex.log n = -(Complex.log n * s) by ring, Complex.exp_neg]
    field_simp
  rw [fourier_real_eq_integral_exp_smul, ← integral_congr_ae (.of_forall hpoint),
    integral_tsum hmeas hnorm, tsum_congr hint, tsum_mul_left]
  have hm := LSeries_zeta_mul_Lseries_moebius hs1
  rw [LSeries_zeta_eq_riemannZeta hs1] at hm
  unfold Gz qz; simp only [abs_of_pos hσ]
  rw [show (1 + σ + 2 * π * I * w : ℂ) = s + 1 by rw [hs]; ring,
    if_neg fun h => hs0 (by linear_combination h), add_sub_cancel_right, mul_inv,
    show ∑' n, LSeries.term (fun n => (moebius n : ℂ)) (s + 1) n = (riemannZeta (s + 1))⁻¹ from
      eq_inv_of_mul_eq_one_right hm, mul_comm]

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  let F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd
  let ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ)
  let K : ℝ → ℂ := 𝓕 ψ
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := SchwartzMap.fourier_coe F
  have hKi : Integrable K := hKS ▸ (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    simpa [hKS] using (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hφd.continuous.fourierInv_fourier_eq
      (hφd.continuous.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [fourierInv_eq] at h
    simpa [K, ψ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] using h
  set B0 := ∫ v, ‖K v‖
  set B1 := ∫ v, |v| * ‖K v‖
  have hB1n : 0 ≤ B1 := integral_nonneg fun _ => by positivity
  rw [Metric.tendsto_atTop']
  intro ε hε
  set L : ℝ := 16 * (B1 + 1) / ε
  have hL : 0 < L := by positivity
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hL2 : 8 * B1 / L < ε / 2 := by
    rw [div_lt_iff₀ hL, show ε / 2 * L = 8 * (B1 + 1) by simp only [L]; field_simp; ring]; linarith
  have hscale : Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    let ψL : ℝ → ℂ := fun w => ψ (w / L)
    have hLs : HasCompactSupport ψL := by
      simpa [ψL, ψ, Function.comp_def, div_eq_mul_inv] using
        hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
    have key : ∀ t : ℝ, ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v = 𝓕 (fun w : ℝ => ψL w * Gz (0, w)) (-t) := by
      intro t
      set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * I * t * w) * ψL w with hψt
      have hψtc : Continuous ψt := by have : Continuous ψL := hφd.continuous.comp (by fun_prop); fun_prop
      have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport hLs.mul_left
      have hF : ∀ u : ℝ, 𝓕 ψt u = L * K (L * (u - t)) := fun u => by
        dsimp only [K]; rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
        have h := Measure.integral_comp_div
          (fun w : ℝ => Complex.exp (((-2 * π * w * (L * (u - t)) : ℝ) : ℂ) * I) • ψ w) L
        rw [abs_of_pos hL, Complex.real_smul] at h
        rw [← h]; congr 1; funext w; simp only [hψt, ψL, smul_eq_mul]
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; field_simp; ring
      let a : ℝ → ℝ → ℂ := fun σ u => ((hh u * exp (-σ * u) : ℝ) : ℂ)
      have hpos : ∀ σ : ℝ, 0 < σ → ∫ v : ℝ, a σ (t + v / L) * K v = ∫ w : ℝ, ψt w * Gz (σ, w) := by
        intro σ hσ
        have hi : IntegrableOn (fun u : ℝ => 2 * exp (-σ * u)) (Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).const_mul 2
        have hg : Integrable (a σ) := Integrable.ofReal <|
          (hi.integrable_indicator measurableSet_Ici).mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable
            (.of_forall fun u => by
              show ‖hh u * exp (-σ * u)‖ ≤ _
              by_cases hu : 0 ≤ u
              · rw [indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
                exact mul_le_mul_of_nonneg_right (hh_abs u) (exp_pos _).le
              · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]; exact indicator_nonneg (fun _ _ => by positivity) _)
        have hflip : ∫ u : ℝ, 𝓕 ψt u • a σ u = ∫ w : ℝ, ψt w • 𝓕 (a σ) w := by
          simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
            continuous_fourierChar continuous_inner hψti hg)
        simp only [hF, smul_eq_mul, a, laplace σ _ hσ] at hflip
        rw [← hflip]
        have e := Measure.integral_comp_div (fun v : ℝ => L * K (L * v) * a σ (t + v)) L
        rw [abs_of_pos hL, Complex.real_smul,
          show ∫ x : ℝ, L * K (L * (x / L)) * a σ (t + x / L) = L * ∫ x : ℝ, a σ (t + x / L) * K x by
            rw [← integral_const_mul]; congr 1; funext x; rw [mul_div_cancel₀ _ hL.ne']; ring,
          ← integral_sub_right_eq_self (fun v : ℝ => L * K (L * v) * a σ (t + v)) t,
          show ∫ u : ℝ, L * K (L * (u - t)) * a σ (t + (u - t)) = ∫ u : ℝ, L * K (L * (u - t)) * a σ u by
            congr 1; funext u; congr 2; ring] at e
        exact mul_left_cancel₀ hLne e
      set sg : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hsgp : ∀ n, 0 < sg n := fun _ => by positivity
      have L1 : Tendsto (fun n => ∫ v : ℝ, a (sg n) (t + v / L) * K v)
          atTop (𝓝 (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)) := by
        refine tendsto_integral_of_dominated_convergence (fun v => 2 * ‖K v‖)
          (fun _ => (Complex.measurable_ofReal.comp ((hh_meas.comp (by fun_prop)).mul
            (by fun_prop))).aestronglyMeasurable.mul hKi.aestronglyMeasurable)
          (hKi.norm.const_mul 2) (fun n => .of_forall fun v => ?_) (.of_forall fun v => ?_)
        · rw [norm_mul, Complex.norm_real, norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hu : 0 ≤ t + v / L
          · have : exp (-sg n * (t + v / L)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hsgp n])
            nlinarith [hh_abs (t + v / L), exp_pos (-sg n * (t + v / L))]
          · rw [hh_neg _ (not_le.1 hu)]; simp
        · refine Tendsto.mul_const _ ((Complex.continuous_ofReal.tendsto _).comp ?_)
          simpa using ((hsg0.neg.mul_const (t + v / L)).rexp).const_mul (hh (t + v / L))
      have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
        obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          hLs.isCompact).exists_bound_of_continuousOn Gz_cont.continuousOn
        refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C)
          (fun _ => (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable)
          (hψti.norm.mul_const C) (fun n => .of_forall fun w => ?_)
          (.of_forall fun w =>
            ((Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)).const_mul _)
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψL
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le,
            (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩, hw⟩) (norm_nonneg _)
        · simp [hψt, image_eq_zero_of_notMem_tsupport hw]
      rw [tendsto_nhds_unique L1 (L2.congr fun n => by rw [hpos _ (hsgp n)]), fourier_real_eq_integral_exp_smul]
      congr 1; funext w; simp only [hψt, smul_eq_mul]; rw [mul_assoc]; congr 2; push_cast; ring
    simp only [key]
    exact (zero_at_infty_fourier (fun w : ℝ => ψL w * Gz (0, w))).comp
      (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  have hlim : Tendsto (fun t : ℝ => 2 * exp (-t) * B0 + ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const B0).add hscale.norm
  obtain ⟨T, hT⟩ := (hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) :=
    hKi.bdd_mul (c := 2) (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun _ => by rw [Complex.norm_real]; exact hh_abs _)
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 8 * B1 / L + 2 * exp (-t) * B0 := by
    rw [show (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v by rw [integral_const_mul, hKint, mul_one],
      ← integral_sub (hKi.const_mul _) hhi]
    refine (norm_integral_le_of_norm_le ((hK1.const_mul (8 / L)).add (hKi.norm.const_mul (2 * exp (-t))))
      (.of_forall fun v => ?_)).trans_eq ?_
    · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
      have hosc := hh_osc (t + v / L) t
      rw [sub_add_cancel_left, abs_neg, abs_div, abs_of_pos hL] at hosc
      dsimp only [Pi.add_apply]; exact (mul_le_mul_of_nonneg_right hosc (norm_nonneg (K v))).trans_eq (by ring)
    · simp only [Pi.add_apply]; rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
  have h3 := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
    (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
  rw [sub_add_cancel, Complex.norm_real, norm_eq_abs] at h3
  rw [dist_zero_right, norm_eq_abs]; linarith [hT t ht.le]

theorem mm_lim : Tendsto mm atTop (𝓝 0) := by
  refine (hh_lim.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [hh, exp_log (show (0 : ℝ) < N by exact_mod_cast hN)]

noncomputable def Ff : ArithmeticFunction ℝ := ⟨fun n => mu n * (n / n.totient), by simp⟩
noncomputable def rr : ArithmeticFunction ℝ := ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * Ff

lemma rr_mult : rr.IsMultiplicative := by
  refine isMultiplicative_zeta.natCast.mul ⟨by simp [Ff, mu], fun {m n} hmn => ?_⟩
  simp only [Ff, coe_mk, mu, isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast; rw [mul_div_mul_comm]; ring

lemma rr_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : rr (p ^ (k + 1)) = -(1 / ((p : ℝ) - 1)) := by
  rw [rr, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ', sum_eq_zero]
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [Ff, coe_mk, zero_add, pow_one, pow_zero, mu, moebius_apply_prime hp, moebius_apply_one,
      Nat.totient_prime hp, Nat.totient_one, Nat.cast_sub hp.one_lt.le]
    push_cast; field_simp; ring
  · intro i _
    simp only [Ff, coe_mk, mu]
    rw [moebius_apply_prime_pow hp (Nat.succ_ne_zero _), if_neg (by omega)]; simp

lemma rr_summ : Summable fun n : ℕ => |rr n| / n := by
  let f : ℕ → ℝ := fun n => |rr n| / n
  have hf0 : ∀ n, 0 ≤ f n := fun _ => by positivity
  have f1 : f 1 = 1 := by simp [f, rr_mult.map_one]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun hmn => by
    simp only [f, rr_mult.map_mul_of_coprime hmn, abs_mul, Nat.cast_mul, mul_div_mul_comm]
  have hpp : ∀ p : ℕ, p.Prime → HasSum (fun k : ℕ => f (p ^ k)) (1 + 1 / ((p : ℝ) - 1) ^ 2) := fun p hp => by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hg := (hasSum_geometric_of_lt_one (r := 1 / (p : ℝ)) (by positivity)
      (by rw [div_lt_one (by linarith)]; exact hp1)).mul_left (1 / ((p : ℝ) - 1) * (1 / p))
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [sum_range_one, pow_zero, f1, add_sub_cancel_left]
    rw [show 1 / ((p : ℝ) - 1) * (1 / p) * (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) ^ 2 by
      rw [show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by field_simp]; field_simp] at hg
    refine hg.congr_fun fun k => ?_
    simp only [f, rr_pp hp, abs_neg, abs_of_pos (one_div_pos.2 (by linarith : 0 < (p : ℝ) - 1))]
    push_cast; rw [div_pow, one_pow, pow_succ]; field_simp
  refine summable_of_sum_range_le (c := exp (∑' k : ℕ, 1 / (k : ℝ) ^ 2)) hf0 fun n => ?_
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum f1 hmul
    (fun {p} hp => by simpa [norm_of_nonneg (hf0 _)] using (hpp p hp).summable) n
  have hle : ∑ k ∈ range n, f k ≤ ∑' m : n.smoothNumbers, f m := by
    rw [← sum_filter_of_ne fun k hk hne =>
        Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero fun h0 => hne (by simp [f, h0])) (mem_range.1 hk),
      ← sum_subtype_eq_sum_filter]
    exact (by simpa [norm_of_nonneg (hf0 _)] using hs.1 : Summable fun m : n.smoothNumbers => f m).sum_le_tsum
      _ fun _ _ => hf0 _
  refine hle.trans ?_
  rw [hs.2.tsum_eq]
  refine (prod_le_prod (g := fun p : ℕ => exp (1 / ((p : ℝ) - 1) ^ 2)) (fun _ _ => tsum_nonneg fun _ => hf0 _)
    fun p hp => by rw [(hpp p (Nat.prime_of_mem_primesBelow hp)).tsum_eq, add_comm]; exact add_one_le_exp _).trans ?_
  rw [← exp_sum]
  refine exp_le_exp.2 ?_
  rw [show ∑ p ∈ n.primesBelow, 1 / ((p : ℝ) - 1) ^ 2 =
      ∑ k ∈ n.primesBelow.image (fun p : ℕ => p - 1), 1 / (k : ℝ) ^ 2 by
    rw [sum_image fun a ha b hb hab => by
      have := (Nat.prime_of_mem_primesBelow ha).two_le
      have := (Nat.prime_of_mem_primesBelow hb).two_le; omega]
    exact sum_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primesBelow hp).one_lt.le]; simp]
  exact (summable_one_div_nat_pow.2 one_lt_two).sum_le_tsum _ fun _ _ => by positivity

lemma part_sum (N : ℕ) : ∑ n ∈ Icc 1 N, mu n / n.totient = ∑ d ∈ Icc 1 N, rr d / d * mm (N / d) := by
  let μR : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℤ)
  have hFeq : Ff = rr * μR := by
    have h : μR * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
    rw [rr, mul_comm, ← mul_assoc, h, one_mul]
  unfold mm; rw [← conv_sum (fun d => rr d / d) (fun k => mu k / k) N]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.1 hn).1; omega : n ≠ 0)
  have h : Ff n = (rr * μR) n := by rw [← hFeq]
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => rr a * μR b)] at h
  rw [show mu n / n.totient = Ff n / n by simp only [Ff, coe_mk]; field_simp, h, sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1]; rfl

end A097945

open A097945 Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a097945.main := by
  suffices Tendsto (fun N : ℕ => ∑' d : ℕ, if d ∈ Icc 1 N then rr d / d * mm (N / d) else 0)
      atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) by
    rw [tsum_zero] at this
    exact this.congr fun N => by
      rw [tsum_eq_sum (s := Icc 1 N) (fun _ hd => if_neg hd), sum_congr rfl fun _ hd => if_pos hd]
      exact (part_sum N).symm
  refine tendsto_tsum_of_dominated_convergence (rr_summ.mul_left 2) (fun d => ?_) (.of_forall fun N d => ?_)
  · rcases eq_or_ne d 0 with rfl | hd
    · exact tendsto_const_nhds.congr fun _ => by simp
    · have h1 := (mm_lim.comp (Nat.tendsto_div_const_atTop hd)).const_mul (rr d / d)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop d] with N hN
      rw [if_pos (mem_Icc.2 ⟨Nat.pos_of_ne_zero hd, hN⟩)]; rfl
  · split_ifs
    · rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_natCast, Real.norm_eq_abs, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (mm_bd _) (by positivity)
    · rw [norm_zero]; positivity
