import OMAStatements.S_mo_387505
import Mathlib

namespace OMA.S_mo_387505_Proof

open OMA.S_mo_387505 MeasureTheory

private noncomputable def aPt (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)

private noncomputable def bPt (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) + (8 : ℝ)⁻¹ ^ (n + 1)

private noncomputable def phiTerm (n : ℕ) (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (aPt n) (bPt n) then (2 : ℝ) ^ (n + 1) else 0

private noncomputable def phi (s : ℝ) : ℝ := ∑' n : ℕ, phiTerm n s

private lemma aPt_pos (n : ℕ) : 0 < aPt n := by
  unfold aPt; positivity

private lemma aPt_lt_bPt (n : ℕ) : aPt n < bPt n := by
  unfold aPt bPt
  have h : (0 : ℝ) < (8 : ℝ)⁻¹ ^ (n + 1) := by positivity
  linarith

private lemma bPt_lt_aPt_of_lt {m n : ℕ} (hmn : m < n) : bPt n < aPt m := by
  unfold aPt bPt
  have h1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (8 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 3) := by
    have h8 : (8 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ (3 * (n + 1)) := by
      rw [pow_mul]
      norm_num
    rw [h8]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (2 : ℝ)⁻¹ ^ (m + 2) + (2 : ℝ)⁻¹ ^ (m + 3) < (2 : ℝ)⁻¹ ^ (m + 1) := by
    have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    have e2 : (2 : ℝ)⁻¹ ^ (m + 2) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (m + 1) := by ring
    have e3 : (2 : ℝ)⁻¹ ^ (m + 3) = (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (m + 1) := by ring
    linarith
  linarith

private lemma bPt_le_bPt_zero (n : ℕ) : bPt n ≤ bPt 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_rfl
  · exact (bPt_lt_aPt_of_lt hn).le.trans (aPt_lt_bPt 0).le

private lemma bPt_zero_lt_one : bPt 0 < 1 := by
  unfold bPt; norm_num

private lemma bPt_lt_two_pi (n : ℕ) : bPt n < 2 * Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : bPt n < 1 := (bPt_le_bPt_zero n).trans_lt bPt_zero_lt_one
  linarith

private lemma Icc_sub_Ioc (n : ℕ) : Set.Icc (aPt n) (bPt n) ⊆ Set.Ioc 0 (2 * Real.pi) := by
  intro s hs
  exact ⟨(aPt_pos n).trans_le hs.1, (hs.2.trans_lt (bPt_lt_two_pi n)).le⟩

private lemma disjoint_Icc_ab {m n : ℕ} (hne : m ≠ n) :
    Disjoint (Set.Icc (aPt m) (bPt m)) (Set.Icc (aPt n) (bPt n)) := by
  rw [Set.disjoint_left]
  intro s hsm hsn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := bPt_lt_aPt_of_lt hlt
    linarith [hsm.1, hsn.2]
  · have := bPt_lt_aPt_of_lt hgt
    linarith [hsn.1, hsm.2]

private lemma phiTerm_summable (s : ℝ) : Summable (fun n : ℕ => phiTerm n s) := by
  by_cases h : ∃ n : ℕ, s ∈ Set.Icc (aPt n) (bPt n)
  · rcases h with ⟨n, hn⟩
    refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
    have hne : m ≠ n := Finset.notMem_singleton.mp hm
    have hnot : s ∉ Set.Icc (aPt m) (bPt m) :=
      Set.disjoint_right.mp (disjoint_Icc_ab hne) hn
    simp [phiTerm, hnot]
  · push Not at h
    have hzero : (fun n : ℕ => phiTerm n s) = 0 := by
      ext n
      simp [phiTerm, h n]
    rw [hzero]
    exact summable_zero

private lemma phi_eq_of_mem {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (aPt n) (bPt n)) :
    phi s = (2 : ℝ) ^ (n + 1) := by
  unfold phi
  rw [tsum_eq_single n]
  · simp [phiTerm, hs]
  · intro m hm
    have hnot : s ∉ Set.Icc (aPt m) (bPt m) :=
      Set.disjoint_right.mp (disjoint_Icc_ab hm) hs
    simp [phiTerm, hnot]

private lemma phi_eq_zero_of_forall_notMem {s : ℝ}
    (hs : ∀ n : ℕ, s ∉ Set.Icc (aPt n) (bPt n)) : phi s = 0 := by
  unfold phi
  have hzero : ∀ n : ℕ, phiTerm n s = 0 := fun n => by simp [phiTerm, hs n]
  simp_rw [hzero]
  exact tsum_zero

private lemma phi_nonneg (s : ℝ) : 0 ≤ phi s := by
  by_cases h : ∃ n : ℕ, s ∈ Set.Icc (aPt n) (bPt n)
  · rcases h with ⟨n, hn⟩
    rw [phi_eq_of_mem hn]
    positivity
  · push Not at h
    rw [phi_eq_zero_of_forall_notMem h]

private lemma phi_le_pow_of_gt {N : ℕ} {s : ℝ} (hs : bPt N < s) :
    phi s ≤ (2 : ℝ) ^ N := by
  by_cases h : ∃ n : ℕ, s ∈ Set.Icc (aPt n) (bPt n)
  · rcases h with ⟨n, hn⟩
    rw [phi_eq_of_mem hn]
    have hlt : n < N := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hNlt
      · linarith [hn.2]
      · have := bPt_lt_aPt_of_lt hNlt
        linarith [aPt_lt_bPt N, hn.2]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · push Not at h
    rw [phi_eq_zero_of_forall_notMem h]
    positivity

private lemma phiTerm_measurable (n : ℕ) : Measurable (phiTerm n) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

private lemma phi_measurable : Measurable phi := by
  have hlim : ∀ s : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, phiTerm n s)
      Filter.atTop (nhds (phi s)) := fun s => (phiTerm_summable s).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum _ fun n _ => phiTerm_measurable n)
    (tendsto_pi_nhds.mpr hlim)

private lemma enorm_phi_eq_tsum (s : ℝ) : ‖phi s‖ₑ = ∑' n : ℕ, ‖phiTerm n s‖ₑ := by
  by_cases h : ∃ n : ℕ, s ∈ Set.Icc (aPt n) (bPt n)
  · rcases h with ⟨n, hn⟩
    rw [phi_eq_of_mem hn, tsum_eq_single n]
    · simp [phiTerm, hn]
    · intro m hm
      have hnot : s ∉ Set.Icc (aPt m) (bPt m) :=
        Set.disjoint_right.mp (disjoint_Icc_ab hm) hn
      simp [phiTerm, hnot]
  · push Not at h
    rw [phi_eq_zero_of_forall_notMem h, enorm_zero]
    symm
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    simp [phiTerm, h n]

private lemma lintegral_enorm_phiTerm (n : ℕ) :
    ∫⁻ s in Set.Ioc 0 (2 * Real.pi), ‖phiTerm n s‖ₑ = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 1)) := by
  have heq : (fun s : ℝ => ‖phiTerm n s‖ₑ) =
      Set.indicator (Set.Icc (aPt n) (bPt n)) (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (n + 1))) := by
    ext s
    unfold phiTerm Set.indicator
    split_ifs
    · rw [Real.enorm_of_nonneg (by positivity)]
    · simp
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const,
    Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Icc_sub_Ioc n), Real.volume_Icc]
  have hsub : bPt n - aPt n = (8 : ℝ)⁻¹ ^ (n + 1) := by unfold aPt bPt; ring
  rw [hsub, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_pow]
  norm_num

private lemma phi_integrableOn : IntegrableOn phi (Set.Ioc 0 (2 * Real.pi)) volume := by
  refine ⟨phi_measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [enorm_phi_eq_tsum]
  rw [lintegral_tsum (fun n => (phiTerm_measurable n).enorm.aemeasurable)]
  simp_rw [lintegral_enorm_phiTerm]
  have hsumm : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ (n + 1)) := by
    have : (fun n : ℕ => (4 : ℝ)⁻¹ ^ (n + 1)) = fun n => (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by
      ext n; rw [pow_succ']
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
  exact ENNReal.ofReal_lt_top

private lemma phi_intervalIntegrable : IntervalIntegrable phi volume 0 (2 * Real.pi) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 phi_integrableOn

private lemma phi_div_s_integrableOn :
    IntegrableOn (fun s : ℝ => phi s * (Real.pi / s)) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hmeas : Measurable (fun s : ℝ => phi s * (Real.pi / s)) :=
    phi_measurable.mul (measurable_const.div measurable_id)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖phi s * (Real.pi / s)‖ₑ ≤ ∑' n : ℕ,
        Set.indicator (Set.Icc (aPt n) (bPt n)) (fun _ => ENNReal.ofReal (Real.pi * (4 : ℝ) ^ (n + 1))) s := by
    intro s hs
    by_cases h : ∃ n : ℕ, s ∈ Set.Icc (aPt n) (bPt n)
    · rcases h with ⟨n, hn⟩
      rw [phi_eq_of_mem hn, tsum_eq_single n]
      · simp only [Set.indicator_of_mem hn]
        rw [Real.enorm_of_nonneg (mul_nonneg (by positivity) (div_nonneg Real.pi_pos.le hs.1.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsge : aPt n ≤ s := hn.1
        have hdiv : Real.pi / s ≤ Real.pi / aPt n :=
          div_le_div_of_nonneg_left Real.pi_pos.le (aPt_pos n) hsge
        have hcalc : (2 : ℝ) ^ (n + 1) * (Real.pi / aPt n) = Real.pi * (4 : ℝ) ^ (n + 1) := by
          unfold aPt
          rw [div_eq_mul_inv, inv_pow, inv_inv]
          have h24 : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ (n + 1) * (Real.pi * (2 : ℝ) ^ (n + 1))
              = Real.pi * ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1)) := by ring
            _ = Real.pi * (4 : ℝ) ^ (n + 1) := by rw [h24]
        calc (2 : ℝ) ^ (n + 1) * (Real.pi / s)
            ≤ (2 : ℝ) ^ (n + 1) * (Real.pi / aPt n) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = Real.pi * (4 : ℝ) ^ (n + 1) := hcalc
      · intro m hm
        have hnot : s ∉ Set.Icc (aPt m) (bPt m) :=
          Set.disjoint_right.mp (disjoint_Icc_ab hm) hn
        simp [Set.indicator_of_notMem hnot]
    · push Not at h
      rw [phi_eq_zero_of_forall_notMem h, zero_mul, enorm_zero]
      exact bot_le
  refine lt_of_le_of_lt (setLIntegral_mono_ae ?_ (Filter.Eventually.of_forall fun s hs => hbound s hs)) ?_
  · exact (Measurable.tsum fun n => measurable_const.indicator measurableSet_Icc).aemeasurable
  rw [lintegral_tsum (fun n => (measurable_const.indicator measurableSet_Icc).aemeasurable)]
  have hterm : ∀ n : ℕ,
      ∫⁻ s in Set.Ioc 0 (2 * Real.pi),
        Set.indicator (Set.Icc (aPt n) (bPt n))
          (fun _ => ENNReal.ofReal (Real.pi * (4 : ℝ) ^ (n + 1))) s =
      ENNReal.ofReal (Real.pi * (2 : ℝ)⁻¹ ^ (n + 1)) := by
    intro n
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Icc_sub_Ioc n), Real.volume_Icc]
    have hsub : bPt n - aPt n = (8 : ℝ)⁻¹ ^ (n + 1) := by unfold aPt bPt; ring
    rw [hsub, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← mul_pow]
    norm_num
  simp_rw [hterm]
  have hsumm : Summable (fun n : ℕ => Real.pi * (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have : (fun n : ℕ => Real.pi * (2 : ℝ)⁻¹ ^ (n + 1)) =
        fun n => (Real.pi * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ n := by
      ext n; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
  exact ENNReal.ofReal_lt_top

private noncomputable def H (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ s in (0 : ℝ)..(2 * Real.pi),
      ((Complex.exp ((s : ℂ) * Complex.I) + z) /
        (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ)

private noncomputable def f (z : ℂ) : ℂ := Complex.exp (H z)

private lemma norm_exp_I_sub_ge (s : ℝ) {z : ℂ} :
    1 - ‖z‖ ≤ ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ := by
  have h1 : ‖Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I s
  have h2 := norm_sub_norm_le (Complex.exp ((s : ℂ) * Complex.I)) z
  linarith

private lemma exp_I_sub_ne_zero (s : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp ((s : ℂ) * Complex.I) - z ≠ 0 := by
  intro h0
  have h1 := norm_exp_I_sub_ge s (z := z)
  rw [h0, norm_zero] at h1
  linarith

private lemma neg_phi_complex_measurable : Measurable (fun s : ℝ => (-(phi s) : ℂ)) :=
  (Complex.continuous_ofReal.measurable.comp phi_measurable).neg

private lemma herglotz_integrand_integrable (z : ℂ) (hz : ‖z‖ < 1) :
    IntervalIntegrable
      (fun s : ℝ =>
        ((Complex.exp ((s : ℂ) * Complex.I) + z) /
          (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ))
      volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hcont : Continuous (fun s : ℝ =>
      (Complex.exp ((s : ℂ) * Complex.I) + z) / (Complex.exp ((s : ℂ) * Complex.I) - z)) := by
    have he : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact (he.add continuous_const).div (he.sub continuous_const) fun s => exp_I_sub_ne_zero s hz
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ =>
        ((Complex.exp ((s : ℂ) * Complex.I) + z) /
          (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hcont.aestronglyMeasurable.mul neg_phi_complex_measurable.aestronglyMeasurable
  have hbd : IntegrableOn (fun s : ℝ => ((2 : ℝ) / (1 - ‖z‖)) * phi s)
      (Set.Ioc 0 (2 * Real.pi)) volume := phi_integrableOn.const_mul _
  refine hbd.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg s)]
  refine mul_le_mul_of_nonneg_right ?_ (phi_nonneg s)
  have hnum : ‖Complex.exp ((s : ℂ) * Complex.I) + z‖ ≤ 2 := by
    calc ‖Complex.exp ((s : ℂ) * Complex.I) + z‖
        ≤ ‖Complex.exp ((s : ℂ) * Complex.I)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [Complex.norm_exp_ofReal_mul_I]
      _ ≤ 2 := by linarith
  have hden : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  exact div_le_div₀ (by norm_num) hnum hden (norm_exp_I_sub_ge s)

private lemma H_differentiableOn : DifferentiableOn ℂ H (Metric.ball 0 1) := by
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hball_sub : ∀ w ∈ Metric.ball z₀ δ, ‖w‖ ≤ 1 - δ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by
      calc ‖w‖ = ‖z₀ + (w - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_add_le _ _
    dsimp [δ] at hw ⊢
    linarith
  have hball_lt : ∀ w ∈ Metric.ball z₀ δ, ‖w‖ < 1 := fun w hw => by
    have := hball_sub w hw; linarith
  let F : ℂ → ℝ → ℂ := fun w s =>
    ((Complex.exp ((s : ℂ) * Complex.I) + w) /
      (Complex.exp ((s : ℂ) * Complex.I) - w)) * (-(phi s) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w s =>
    ((2 * Complex.exp ((s : ℂ) * Complex.I)) /
      (Complex.exp ((s : ℂ) * Complex.I) - w) ^ 2) * (-(phi s) : ℂ)
  have hcont_F : ∀ w, ‖w‖ < 1 →
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro w hw
    have he : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hc : Continuous (fun s : ℝ =>
        (Complex.exp ((s : ℂ) * Complex.I) + w) / (Complex.exp ((s : ℂ) * Complex.I) - w)) :=
      (he.add continuous_const).div (he.sub continuous_const) fun s => exp_I_sub_ne_zero s hw
    exact hc.aestronglyMeasurable.mul neg_phi_complex_measurable.aestronglyMeasurable
  have hF_meas : ∀ᶠ w in nhds z₀,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδpos) fun w hw =>
      hcont_F w (hball_lt w hw)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    have he : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hc : Continuous (fun s : ℝ =>
        (2 * Complex.exp ((s : ℂ) * Complex.I)) / (Complex.exp ((s : ℂ) * Complex.I) - z₀) ^ 2) :=
      (continuous_const.mul he).div ((he.sub continuous_const).pow 2)
        fun s => pow_ne_zero 2 (exp_I_sub_ne_zero s hz₀)
    exact hc.aestronglyMeasurable.mul neg_phi_complex_measurable.aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z₀ δ, ‖F' w s‖ ≤ (2 / δ ^ 2) * phi s := by
    refine Filter.Eventually.of_forall fun s _ w hw => ?_
    dsimp only [F']
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (phi_nonneg s), Complex.norm_exp_ofReal_mul_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (phi_nonneg s)
    have hden : δ ≤ ‖Complex.exp ((s : ℂ) * Complex.I) - w‖ := by
      have h1 := norm_exp_I_sub_ge s (z := w)
      have h2 := hball_sub w hw
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hδpos 2)
      (pow_le_pow_left₀ hδpos.le hden 2)
  have hbound_int : IntervalIntegrable (fun s : ℝ => (2 / δ ^ 2) * phi s) volume 0 (2 * Real.pi) :=
    phi_intervalIntegrable.const_mul _
  have hdiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z₀ δ, HasDerivAt (fun x => F x s) (F' w s) w := by
    refine Filter.Eventually.of_forall fun s _ w hw => ?_
    set e := Complex.exp ((s : ℂ) * Complex.I)
    have hne : e - w ≠ 0 := exp_I_sub_ne_zero s (hball_lt w hw)
    have hd1 : HasDerivAt (fun x : ℂ => e + x) 1 w := (hasDerivAt_id w).const_add e
    have hd2 : HasDerivAt (fun x : ℂ => e - x) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub e
    have hdiv := hd1.div hd2 hne
    have hsimp : (1 * (e - w) - (e + w) * (-1)) / (e - w) ^ 2 = (2 * e) / (e - w) ^ 2 := by
      congr 1; ring
    rw [hsimp] at hdiv
    exact hdiv.mul_const (-(phi s) : ℂ)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδpos) hF_meas (herglotz_integrand_integrable z₀ hz₀)
    hF'_meas hbound hbound_int hdiff
  exact (hres.2.const_mul (1 / (2 * Real.pi : ℂ))).differentiableAt.differentiableWithinAt

private lemma f_differentiableOn : DifferentiableOn ℂ f (Metric.ball 0 1) :=
  Complex.differentiable_exp.comp_differentiableOn H_differentiableOn

private lemma herglotz_re (s : ℝ) (z : ℂ) :
    ((Complex.exp ((s : ℂ) * Complex.I) + z) /
      (Complex.exp ((s : ℂ) * Complex.I) - z)).re =
    (1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2 := by
  set w := Complex.exp ((s : ℂ) * Complex.I)
  have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I s
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hsq, h, one_pow]
  have hzsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hden : Complex.normSq (w - z) = ‖w - z‖ ^ 2 := (Complex.sq_norm (w - z)).symm
  rw [Complex.div_re, hden, ← add_div]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith

private lemma neg_H_re_eq {z : ℂ} (hz : ‖z‖ < 1) :
    -(H z).re = (1 / (2 * Real.pi)) *
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s := by
  unfold H
  have hcoeff : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hint := herglotz_integrand_integrable z hz
  have hre : (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((Complex.exp ((s : ℂ) * Complex.I) + z) /
        (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ)).re =
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        (((Complex.exp ((s : ℂ) * Complex.I) + z) /
          (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre]
  have hpt : ∀ s : ℝ,
      (((Complex.exp ((s : ℂ) * Complex.I) + z) /
        (Complex.exp ((s : ℂ) * Complex.I) - z)) * (-(phi s) : ℂ)).re =
      -(((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s) := by
    intro s
    rw [show (-(phi s) : ℂ) = ((-phi s : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, herglotz_re s z]
    ring
  simp_rw [hpt, intervalIntegral.integral_neg]
  ring

private lemma poisson_integrand_integrable {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable
      (fun s : ℝ => ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s)
      volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hcont : Continuous (fun s : ℝ =>
      (1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) := by
    have he : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.div ((he.sub continuous_const).norm.pow 2) fun s =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_I_sub_ne_zero s hz))
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hcont.aestronglyMeasurable.mul phi_measurable.aestronglyMeasurable
  have hbd : IntegrableOn (fun s : ℝ => ((1 : ℝ) / (1 - ‖z‖) ^ 2) * phi s)
      (Set.Ioc 0 (2 * Real.pi)) volume := phi_integrableOn.const_mul _
  refine hbd.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
  have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2 :=
    div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hnonneg (phi_nonneg s))]
  refine mul_le_mul_of_nonneg_right ?_ (phi_nonneg s)
  have hden : 0 < (1 - ‖z‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hz)
  exact div_le_div₀ zero_le_one (by nlinarith [norm_nonneg z]) hden
    (pow_le_pow_left₀ (sub_nonneg.mpr hz.le) (norm_exp_I_sub_ge s) 2)

private lemma norm_f_eq (z : ℂ) :
    ‖f z‖ = Real.exp (-(-(H z).re)) := by
  unfold f
  rw [Complex.norm_exp, neg_neg]

private lemma f_bounded : IsBoundedOnDisk f := by
  refine ⟨1, fun z hz => ?_⟩
  rw [norm_f_eq]
  have hnonneg : 0 ≤ -(H z).re := by
    rw [neg_H_re_eq hz]
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg (by positivity) fun s _ => ?_
    have hnum : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact mul_nonneg (div_nonneg hnum (sq_nonneg _)) (phi_nonneg s)
  calc Real.exp (-(-(H z).re)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma norm_exp_I_sub_polar_sq (s r θ : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
    (1 - r) ^ 2 + 4 * r * Real.sin ((s - θ) / 2) ^ 2 := by
  have hfac : Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp (((s - θ : ℝ) : ℂ) * Complex.I) - (r : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) (r : ℂ)]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have hcos : Real.cos (s - θ) = 1 - 2 * Real.sin ((s - θ) / 2) ^ 2 := by
    have := Real.cos_two_mul ((s - θ) / 2)
    have h2 : 2 * ((s - θ) / 2) = s - θ := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq ((s - θ) / 2)
    linarith
  have hsc2 := Real.sin_sq_add_cos_sq (s - θ)
  have hexp : (Real.cos (s - θ) - r) * (Real.cos (s - θ) - r) +
      Real.sin (s - θ) * Real.sin (s - θ) =
      Real.sin (s - θ) ^ 2 + Real.cos (s - θ) ^ 2 - 2 * r * Real.cos (s - θ) + r ^ 2 := by
    ring
  rw [hexp, hsc2, hcos]
  ring

private lemma f_not_invertible : ¬ IsInvertibleInHInfty f := by
  rintro ⟨g, -, ⟨M, hM⟩, hfg⟩
  let M' := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'ge : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ ≤ M' := fun z hz =>
    (hM z hz).trans (le_max_left M 1)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.log M' < (2 : ℝ) ^ (n + 1) / (4 * Real.pi) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * Real.pi * Real.log M')
    refine ⟨n, ?_⟩
    have h2 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self (n := n))
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
      exact_mod_cast this
    rw [lt_div_iff₀ (by positivity)]
    linarith
  let t : ℝ := aPt n + (8 : ℝ)⁻¹ ^ (n + 1) / 2
  let r : ℝ := 1 - (8 : ℝ)⁻¹ ^ (n + 1) / 2
  let z : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have h8pos : (0 : ℝ) < (8 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have h8le : (8 : ℝ)⁻¹ ^ (n + 1) ≤ (8 : ℝ)⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hrlt : r < 1 := by dsimp [r]; linarith
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzlt : ‖z‖ < 1 := hz_norm.symm ▸ hrlt
  have hge_int : (2 : ℝ) ^ (n + 1) / (4 * Real.pi) ≤ -(H z).re := by
    rw [neg_H_re_eq hzlt]
    have hInt : IntegrableOn
        (fun s : ℝ => ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (poisson_integrand_integrable hzlt)
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hsub_meas : Set.Ioc (aPt n) (bPt n) ⊆ Set.Ioc 0 (2 * Real.pi) :=
      Set.Ioc_subset_Icc_self.trans (Icc_sub_Ioc n)
    have hstep1 :
        ∫ s in Set.Ioc (aPt n) (bPt n),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s ≤
        ∫ s in Set.Ioc 0 (2 * Real.pi),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s := by
      refine setIntegral_mono_set hInt ?_ (Filter.Eventually.of_forall hsub_meas)
      refine Filter.Eventually.of_forall fun s => ?_
      exact mul_nonneg (div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)) (phi_nonneg s)
    have hstep2 : (8 : ℝ) ^ (n + 1) / 2 * (2 : ℝ) ^ (n + 1) * (bPt n - aPt n) ≤
        ∫ s in Set.Ioc (aPt n) (bPt n),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s := by
      have hconst : ∫ _ in Set.Ioc (aPt n) (bPt n), ((8 : ℝ) ^ (n + 1) / 2 * (2 : ℝ) ^ (n + 1)) =
          (8 : ℝ) ^ (n + 1) / 2 * (2 : ℝ) ^ (n + 1) * (bPt n - aPt n) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm,
          Real.volume_real_Ioc_of_le (aPt_lt_bPt n).le]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hInt.mono_set hsub_meas) measurableSet_Ioc fun s hs => ?_
      have hsIcc : s ∈ Set.Icc (aPt n) (bPt n) := Set.Ioc_subset_Icc_self hs
      rw [phi_eq_of_mem hsIcc, hz_norm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [norm_exp_I_sub_polar_sq]
      have habs : |s - t| ≤ 1 - r := by
        have h1 : 1 - r = (8 : ℝ)⁻¹ ^ (n + 1) / 2 := by dsimp [r]; ring
        have h1s : aPt n ≤ s := hsIcc.1
        have h2s : s ≤ bPt n := hsIcc.2
        dsimp [aPt, bPt] at h1s h2s
        rw [h1, abs_le]
        dsimp [t, aPt]
        constructor <;> linarith
      have hsin : |Real.sin ((s - t) / 2)| ≤ (1 - r) / 2 := by
        calc |Real.sin ((s - t) / 2)|
            ≤ |(s - t) / 2| := Real.abs_sin_le_abs
          _ = |s - t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (1 - r) / 2 := by linarith
      have hsin_sq : Real.sin ((s - t) / 2) ^ 2 ≤ ((1 - r) / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have hden_le : (1 - r) ^ 2 + 4 * r * Real.sin ((s - t) / 2) ^ 2 ≤ 2 * (1 - r) ^ 2 := by
        nlinarith [hrpos, hrlt, hsin_sq]
      have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin ((s - t) / 2) ^ 2 := by
        have : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrlt)
        nlinarith [hrpos, sq_nonneg (Real.sin ((s - t) / 2))]
      have hnum_ge : 1 - r ≤ 1 - r ^ 2 := by nlinarith [hrpos, hrlt]
      have hfrac : (8 : ℝ) ^ (n + 1) / 2 = (1 - r) / (4 * (1 - r) ^ 2) := by
        have h1r : 1 - r = (8 : ℝ)⁻¹ ^ (n + 1) / 2 := by dsimp [r]; ring
        have h1rpos : 1 - r ≠ 0 := (sub_pos.mpr hrlt).ne'
        rw [show (1 - r) / (4 * (1 - r) ^ 2) = 1 / (4 * (1 - r)) by field_simp]
        rw [h1r, inv_pow]
        field_simp
        ring
      calc (8 : ℝ) ^ (n + 1) / 2
          = (1 - r) / (4 * (1 - r) ^ 2) := hfrac
        _ ≤ (1 - r) / (2 * (1 - r) ^ 2) := by
            refine div_le_div_of_nonneg_left (sub_nonneg.mpr hrlt.le) (by positivity) ?_
            nlinarith [sq_pos_of_pos (sub_pos.mpr hrlt)]
        _ ≤ (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin ((s - t) / 2) ^ 2) :=
            div_le_div₀ (by nlinarith) hnum_ge hden_pos hden_le
    have hcalc : (1 / (2 * Real.pi)) * ((8 : ℝ) ^ (n + 1) / 2 * (2 : ℝ) ^ (n + 1) * (bPt n - aPt n)) =
        (2 : ℝ) ^ (n + 1) / (4 * Real.pi) := by
      have hsub : bPt n - aPt n = (8 : ℝ)⁻¹ ^ (n + 1) := by unfold aPt bPt; ring
      rw [hsub, inv_pow]
      have h8ne : (8 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    calc (2 : ℝ) ^ (n + 1) / (4 * Real.pi)
        = (1 / (2 * Real.pi)) * ((8 : ℝ) ^ (n + 1) / 2 * (2 : ℝ) ^ (n + 1) * (bPt n - aPt n)) :=
          hcalc.symm
      _ ≤ (1 / (2 * Real.pi)) *
            ∫ s in Set.Ioc 0 (2 * Real.pi),
              ((1 - ‖z‖ ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - z‖ ^ 2) * phi s :=
          mul_le_mul_of_nonneg_left (hstep2.trans hstep1) (by positivity)
  have h1 : (1 : ℝ) ≤ ‖f z‖ * M' := by
    calc (1 : ℝ) = ‖f z * g z‖ := by rw [hfg z hzlt, norm_one]
      _ = ‖f z‖ * ‖g z‖ := norm_mul _ _
      _ ≤ ‖f z‖ * M' := mul_le_mul_of_nonneg_left (hM'ge z hzlt) (norm_nonneg _)
  have h2 : ‖f z‖ * M' < 1 := by
    rw [norm_f_eq, ← Real.exp_log hM'pos, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma poisson_integral_bound {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r < 1) (θ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi),
      (1 - r ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤
    2 * Real.pi ^ 2 := by
  let P : ℝ → ℝ := fun u => (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (u / 2) ^ 2)
  have hP_pos_den : ∀ u : ℝ, 0 < (1 - r) ^ 2 + 4 * r * Real.sin (u / 2) ^ 2 := fun u => by
    have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr2)
    have h2 : 0 ≤ 4 * r * Real.sin (u / 2) ^ 2 := by positivity
    linarith
  have hP_cont : Continuous P :=
    continuous_const.div
      (continuous_const.add (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)))
      fun u => (hP_pos_den u).ne'
  have hP_per : Function.Periodic (fun s => P (s - θ)) (2 * Real.pi) := by
    intro s
    dsimp [P]
    have harg : (s + 2 * Real.pi - θ) / 2 = (s - θ) / 2 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, neg_sq]
  have heq1 : ∫ s in (0 : ℝ)..(2 * Real.pi),
      (1 - r ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      ∫ s in (0 : ℝ)..(2 * Real.pi), P (s - θ) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [norm_exp_I_sub_polar_sq]
  have heq2 : ∫ s in (0 : ℝ)..(2 * Real.pi), P (s - θ) = ∫ u in (-Real.pi)..Real.pi, P u := by
    have hshift := hP_per.intervalIntegral_add_eq (θ - Real.pi) 0
    rw [zero_add] at hshift
    rw [← hshift, show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring]
    rw [intervalIntegral.integral_comp_sub_right P θ]
    congr 1 <;> ring
  rw [heq1, heq2]
  let c : ℝ := Real.pi * (1 - r)
  have hcpos : 0 < c := mul_pos Real.pi_pos (sub_pos.mpr hr2)
  let Q : ℝ → ℝ := fun u => (2 * Real.pi * c) / (c ^ 2 + u ^ 2)
  have hQ_cont : Continuous Q :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun u => by positivity
  have hP_le_Q : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, P u ≤ Q u := by
    intro u hu
    dsimp only [P, Q]
    have habs : |u / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1, hu.2⟩
      linarith
    have hsin_ge : |u| / Real.pi ≤ |Real.sin (u / 2)| := by
      have h1 := Real.mul_le_sin (abs_nonneg (u / 2)) habs
      have h2 : |Real.sin (u / 2)| = Real.sin |u / 2| := by
        rcases le_total 0 (u / 2) with hpos | hneg
        · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos
            (by linarith [hu.2, Real.pi_pos]))]
        · have hsn : Real.sin (u / 2) ≤ 0 := by
            rw [← neg_neg (u / 2), Real.sin_neg]
            exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [hu.1, Real.pi_pos]))
          rw [abs_of_nonpos hneg, Real.sin_neg, abs_of_nonpos hsn]
      rw [h2]
      have h3 : 2 / Real.pi * |u / 2| = |u| / Real.pi := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      linarith
    have hsin_sq : u ^ 2 / Real.pi ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg u) Real.pi_pos.le) hsin_ge 2
      simpa [div_pow, sq_abs] using hsq
    have hden_ge : (1 - r) ^ 2 + u ^ 2 / Real.pi ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin (u / 2) ^ 2 := by
      have : 1 ≤ 4 * r := by linarith
      nlinarith [sq_nonneg (Real.sin (u / 2))]
    have hnum_le : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    have hQeq : (2 * Real.pi * c) / (c ^ 2 + u ^ 2) =
        (2 * (1 - r)) / ((1 - r) ^ 2 + u ^ 2 / Real.pi ^ 2) := by
      dsimp [c]
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      field_simp
    rw [hQeq]
    exact div_le_div₀ (by linarith) hnum_le (by positivity) hden_ge
  have hle_int : ∫ u in (-Real.pi)..Real.pi, P u ≤ ∫ u in (-Real.pi)..Real.pi, Q u :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hP_cont.intervalIntegrable _ _) (hQ_cont.intervalIntegrable _ _) hP_le_Q
  have hftc : ∫ u in (-Real.pi)..Real.pi, Q u =
      2 * Real.pi * Real.arctan (Real.pi / c) - 2 * Real.pi * Real.arctan (-Real.pi / c) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => 2 * Real.pi * Real.arctan (u / c))
      (fun u _ => ?_) (hQ_cont.intervalIntegrable _ _)
    have hd1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) u := (hasDerivAt_id u).div_const c
    have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / c))
        (1 / (1 + (u / c) ^ 2) * (1 / c)) u := by
      change HasDerivAt (Real.arctan ∘ fun x : ℝ => x / c) (1 / (1 + (u / c) ^ 2) * (1 / c)) u
      exact (Real.hasDerivAt_arctan (u / c)).comp u hd1
    have hd3 := hd2.const_mul (2 * Real.pi)
    have hval : 2 * Real.pi * (1 / (1 + (u / c) ^ 2) * (1 / c)) = Q u := by
      dsimp [Q]
      have hcne : c ≠ 0 := hcpos.ne'
      have hdenne : c ^ 2 + u ^ 2 ≠ 0 := by positivity
      field_simp
    rwa [hval] at hd3
  have harctan : 2 * Real.pi * Real.arctan (Real.pi / c) - 2 * Real.pi * Real.arctan (-Real.pi / c) ≤
      2 * Real.pi ^ 2 := by
    have h1 : Real.arctan (Real.pi / c) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have h2 : -(Real.pi / 2) < Real.arctan (-Real.pi / c) := Real.neg_pi_div_two_lt_arctan _
    nlinarith [Real.pi_pos]
  linarith

private lemma bounded_neg_H_re_zero :
    ∃ M : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      -(H ((r : ℂ) * Complex.exp ((0 : ℂ) * Complex.I))).re ≤ M := by
  let M : ℝ := (1 / (2 * Real.pi)) * ∫ s in Set.Ioc 0 (2 * Real.pi), phi s * (Real.pi / s)
  refine ⟨M, fun r hr1 hr2 => ?_⟩
  have hzr : ‖(r : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)‖ = r := by
    simp [abs_of_pos (by linarith : (0 : ℝ) < r)]
  have hzlt : ‖(r : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)‖ < 1 := hzr.symm ▸ hr2
  rw [neg_H_re_eq hzlt, intervalIntegral.integral_of_le (by positivity)]
  dsimp only [M]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hIntL : IntegrableOn
      (fun s : ℝ => ((1 - ‖(r : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)‖ ^ 2) /
        ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)‖ ^ 2) * phi s)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (poisson_integrand_integrable hzlt)
  refine setIntegral_mono_on hIntL phi_div_s_integrableOn measurableSet_Ioc fun s hs => ?_
  rw [hzr, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, norm_exp_I_sub_polar_sq, sub_zero]
  by_cases hs1 : s ≤ bPt 0
  · have hs_le_pi : s / 2 ≤ Real.pi / 2 := by
      have := bPt_zero_lt_one
      have := Real.pi_gt_three
      linarith
    have hsin : s / Real.pi ≤ Real.sin (s / 2) := by
      have h := Real.mul_le_sin (by linarith [hs.1]) hs_le_pi
      have heq : 2 / Real.pi * (s / 2) = s / Real.pi := by ring
      linarith
    have hsin_pos : 0 < Real.sin (s / 2) := by
      have : 0 < s / Real.pi := div_pos hs.1 Real.pi_pos
      linarith
    have hden_ge : 2 * (1 - r) * (s / Real.pi) ≤ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
      have h4r : 1 ≤ 4 * r := by linarith
      have hamgm : 2 * (1 - r) * Real.sin (s / 2) ≤ (1 - r) ^ 2 + Real.sin (s / 2) ^ 2 := by
        nlinarith [sq_nonneg (1 - r - Real.sin (s / 2))]
      nlinarith [sq_nonneg (Real.sin (s / 2)), sub_pos.mpr hr2]
    have hnum_le : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    have hfrac : (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) ≤ Real.pi / s := by
      have h2pos : 0 < 2 * (1 - r) * (s / Real.pi) := by
        have := sub_pos.mpr hr2
        have := hs.1
        positivity
      have heq : Real.pi / s = (2 * (1 - r)) / (2 * (1 - r) * (s / Real.pi)) := by
        have h1ne : 1 - r ≠ 0 := (sub_pos.mpr hr2).ne'
        have hsne : s ≠ 0 := hs.1.ne'
        have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      rw [heq]
      exact div_le_div₀ (by linarith) hnum_le h2pos hden_ge
    calc (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) * phi s
        ≤ (Real.pi / s) * phi s := mul_le_mul_of_nonneg_right hfrac (phi_nonneg s)
      _ = phi s * (Real.pi / s) := mul_comm _ _
  · push Not at hs1
    have hzero : phi s = 0 := by
      refine phi_eq_zero_of_forall_notMem fun n hn => ?_
      have := bPt_le_bPt_zero n
      linarith [hn.2]
    simp [hzero]

private lemma bounded_neg_H_re_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ2pi : θ < 2 * Real.pi) :
    ∃ M : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      -(H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤ M := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, bPt N < θ / 2 := by
    have htend : Filter.Tendsto bPt Filter.atTop (nhds 0) := by
      unfold bPt
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
        (by norm_num : (8 : ℝ)⁻¹ < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using h1.add h2
    exact (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < θ / 2))).exists
  let c₀ : ℝ := min (Real.sin (θ / 4)) (Real.sin ((2 * Real.pi - θ) / 2))
  have hc₀pos : 0 < c₀ := by
    refine lt_min ?_ ?_
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let M : ℝ := (1 / (2 * Real.pi)) *
    ((1 / c₀ ^ 2) * (∫ s in Set.Ioc 0 (2 * Real.pi), phi s) +
      (2 : ℝ) ^ N * (2 * Real.pi ^ 2))
  refine ⟨M, fun r hr1 hr2 => ?_⟩
  have hzr : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzlt : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := hzr.symm ▸ hr2
  rw [neg_H_re_eq hzlt]
  dsimp only [M]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let K : ℝ → ℝ := fun s =>
    (1 - r ^ 2) / ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2
  have hKphi_int : IntervalIntegrable (fun s => K s * phi s) volume 0 (2 * Real.pi) := by
    simpa [K, hzr] using poisson_integrand_integrable hzlt
  have hKphi_intOn : IntegrableOn (fun s => K s * phi s) (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hKphi_int
  have hK_cont : Continuous K := by
    dsimp [K]
    have he : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.div ((he.sub continuous_const).norm.pow 2) fun s =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_I_sub_ne_zero s hzlt))
  have hK_nonneg : ∀ s : ℝ, 0 ≤ K s := fun s =>
    div_nonneg (by nlinarith) (sq_nonneg _)
  have hsplit : ∫ s in (0 : ℝ)..(2 * Real.pi), K s * phi s =
      (∫ s in (0 : ℝ)..(θ / 2), K s * phi s) + (∫ s in (θ / 2)..(2 * Real.pi), K s * phi s) := by
    have hmem : θ / 2 ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
    have h1 : IntervalIntegrable (fun s => K s * phi s) volume 0 (θ / 2) :=
      hKphi_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
    have h2 : IntervalIntegrable (fun s => K s * phi s) volume (θ / 2) (2 * Real.pi) :=
      hKphi_int.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hrew : (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) /
        ‖Complex.exp ((s : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) * phi s) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), K s * phi s := by
    simp_rw [hzr]; rfl
  rw [hrew, hsplit]
  have hpart1 : ∫ s in (0 : ℝ)..(θ / 2), K s * phi s ≤
      (1 / c₀ ^ 2) * ∫ s in Set.Ioc 0 (2 * Real.pi), phi s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hle1 : ∫ s in Set.Ioc 0 (θ / 2), K s * phi s ≤
        ∫ s in Set.Ioc 0 (θ / 2), (1 / c₀ ^ 2) * phi s := by
      refine setIntegral_mono_on
        (hKphi_intOn.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
        ((phi_integrableOn.mono_set (Set.Ioc_subset_Ioc_right (by linarith))).const_mul _)
        measurableSet_Ioc fun s hs => ?_
      refine mul_le_mul_of_nonneg_right ?_ (phi_nonneg s)
      dsimp only [K]
      rw [norm_exp_I_sub_polar_sq]
      have hu1 : θ / 4 ≤ (θ - s) / 2 := by linarith [hs.2]
      have hsin_ge : c₀ ≤ Real.sin ((θ - s) / 2) := by
        rcases le_total ((θ - s) / 2) (Real.pi / 2) with hle | hge
        · exact (min_le_left _ _).trans
            (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hu1)
        · have hsym : Real.sin ((θ - s) / 2) = Real.sin (Real.pi - (θ - s) / 2) :=
            (Real.sin_pi_sub _).symm
          rw [hsym]
          exact (min_le_right _ _).trans
            (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hs.1]))
      have hsin_sq : c₀ ^ 2 ≤ Real.sin ((s - θ) / 2) ^ 2 := by
        have hneg : Real.sin ((s - θ) / 2) = -Real.sin ((θ - s) / 2) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hneg, neg_sq]
        exact pow_le_pow_left₀ hc₀pos.le hsin_ge 2
      have hden_ge : 2 * c₀ ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin ((s - θ) / 2) ^ 2 := by
        have h4r : 2 ≤ 4 * r := by linarith
        nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin ((s - θ) / 2))]
      have hnum_le : 1 - r ^ 2 ≤ 2 := by nlinarith
      calc (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin ((s - θ) / 2) ^ 2)
          ≤ 2 / (2 * c₀ ^ 2) := div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
        _ = 1 / c₀ ^ 2 := by field_simp
    have hle2 : ∫ s in Set.Ioc 0 (θ / 2), (1 / c₀ ^ 2) * phi s ≤
        ∫ s in Set.Ioc 0 (2 * Real.pi), (1 / c₀ ^ 2) * phi s := by
      refine setIntegral_mono_set (phi_integrableOn.const_mul _)
        (Filter.Eventually.of_forall fun s => mul_nonneg (by positivity) (phi_nonneg s))
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith)))
    calc ∫ s in Set.Ioc 0 (θ / 2), K s * phi s
        ≤ ∫ s in Set.Ioc 0 (θ / 2), (1 / c₀ ^ 2) * phi s := hle1
      _ ≤ ∫ s in Set.Ioc 0 (2 * Real.pi), (1 / c₀ ^ 2) * phi s := hle2
      _ = (1 / c₀ ^ 2) * ∫ s in Set.Ioc 0 (2 * Real.pi), phi s := integral_const_mul _ _
  have hpart2 : ∫ s in (θ / 2)..(2 * Real.pi), K s * phi s ≤ (2 : ℝ) ^ N * (2 * Real.pi ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hle1 : ∫ s in Set.Ioc (θ / 2) (2 * Real.pi), K s * phi s ≤
        ∫ s in Set.Ioc (θ / 2) (2 * Real.pi), (2 : ℝ) ^ N * K s := by
      refine setIntegral_mono_on
        (hKphi_intOn.mono_set (Set.Ioc_subset_Ioc_left (by linarith)))
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
          (hK_cont.intervalIntegrable _ _)).const_mul _)
        measurableSet_Ioc fun s hs => ?_
      rw [mul_comm (K s)]
      exact mul_le_mul_of_nonneg_right (phi_le_pow_of_gt (hN.trans hs.1)) (hK_nonneg s)
    have hle2 : ∫ s in Set.Ioc (θ / 2) (2 * Real.pi), (2 : ℝ) ^ N * K s ≤
        ∫ s in Set.Ioc 0 (2 * Real.pi), (2 : ℝ) ^ N * K s := by
      refine setIntegral_mono_set
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1
          (hK_cont.intervalIntegrable _ _)).const_mul _)
        (Filter.Eventually.of_forall fun s => mul_nonneg (by positivity) (hK_nonneg s))
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_left (by linarith)))
    calc ∫ s in Set.Ioc (θ / 2) (2 * Real.pi), K s * phi s
        ≤ ∫ s in Set.Ioc (θ / 2) (2 * Real.pi), (2 : ℝ) ^ N * K s := hle1
      _ ≤ ∫ s in Set.Ioc 0 (2 * Real.pi), (2 : ℝ) ^ N * K s := hle2
      _ = (2 : ℝ) ^ N * ∫ s in Set.Ioc 0 (2 * Real.pi), K s := integral_const_mul _ _
      _ = (2 : ℝ) ^ N * ∫ s in (0 : ℝ)..(2 * Real.pi), K s := by
          rw [intervalIntegral.integral_of_le (by positivity)]
      _ ≤ (2 : ℝ) ^ N * (2 * Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left (poisson_integral_bound hr1 hr2 θ) (by positivity)
  linarith

private lemma f_no_radial_limit_zero (θ : ℝ) : ¬ HasRadialLimitZero f θ := by
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ₀_nonneg : 0 ≤ θ₀ := by
    have h := Int.floor_le (θ / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul := (le_div_iff₀ h2pi).mp h
    dsimp [θ₀, k]
    linarith
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    have h := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul := (div_lt_iff₀ h2pi).mp h
    dsimp [θ₀, k]
    linarith
  have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    have hθ : (θ : ℂ) * Complex.I = (θ₀ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [θ₀]
      push_cast
      ring
    rw [hθ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      -(H ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))).re ≤ M := by
    rcases eq_or_lt_of_le hθ₀_nonneg with h0 | hpos
    · rw [← h0]; exact bounded_neg_H_re_zero
    · exact bounded_neg_H_re_pos hpos hθ₀_lt
  intro hlim
  unfold HasRadialLimitZero at hlim
  simp_rw [hexp_eq] at hlim
  have hnorm_lim : Filter.Tendsto
      (fun r : ℝ => ‖f ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))‖)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa using hlim.norm
  have hev1 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖f ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))‖ < Real.exp (-M) :=
    hnorm_lim.eventually (gt_mem_nhds (Real.exp_pos (-M)))
  have hev2 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), (1 / 2 : ℝ) ≤ r :=
    nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev3 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 :=
    self_mem_nhdsWithin
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact (le_rfl : (1 : ℝ) ≤ 1))
  obtain ⟨r, hr_lt_exp, hr1, hr2⟩ := (hev1.and (hev2.and hev3)).exists
  have hge : Real.exp (-M) ≤ ‖f ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))‖ := by
    rw [norm_f_eq]
    exact Real.exp_le_exp.mpr (by linarith [hM r hr1 hr2])
  linarith

end OMA.S_mo_387505_Proof

open OMA.S_mo_387505 OMA.S_mo_387505_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_387505.main := by
  intro hall
  have houter : IsOuterFunction f := by
    refine ⟨f_differentiableOn, 1, fun s => -phi s, norm_one, phi_intervalIntegrable.neg,
      fun z _ => ?_⟩
    simp [f, H]
  obtain ⟨θ, hθ⟩ := hall f houter f_bounded f_not_invertible
  exact f_no_radial_limit_zero θ hθ
