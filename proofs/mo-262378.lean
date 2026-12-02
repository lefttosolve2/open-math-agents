import OMAStatements.S_mo_262378

namespace MO262378

open MeasureTheory Filter Topology
open scoped ContDiff

private noncomputable def bumpFn : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def testU (x : ℝ) : ℂ := Complex.ofRealCLM (bumpFn x)

private lemma testU_contDiff : ContDiff ℝ ∞ testU :=
  Complex.ofRealCLM.contDiff.comp bumpFn.contDiff

private lemma testU_hasCompactSupport : HasCompactSupport testU :=
  bumpFn.hasCompactSupport.comp_left rfl

private lemma abs_ge_one_of_not_mem_Icc {y : ℝ} (hy : y ∉ Set.Icc (-1 : ℝ) 1) : 1 ≤ |y| := by
  simp only [Set.mem_Icc, not_and, not_le] at hy
  by_cases h1 : -1 ≤ y
  · exact (hy h1).le.trans (le_abs_self y)
  · push Not at h1
    exact (by linarith : 1 ≤ -y).trans (neg_le_abs y)

private lemma bumpFn_eq_zero_of_one_le {y : ℝ} (hy : 1 ≤ |y|) : bumpFn y = 0 := by
  by_contra h
  have hs : y ∈ Function.support (bumpFn : ℝ → ℝ) := h
  rw [bumpFn.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  change |y| < 1 at hs
  linarith

private lemma eLpNorm_testU_lt_top {p : ℝ} (hp : 0 < p) :
    eLpNorm testU (ENNReal.ofReal p) volume < ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop, ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  refine (lt_of_le_of_lt ?_ (by simp [Real.volume_Icc] :
    ∫⁻ y in Set.Icc (-1 : ℝ) 1, (1 : ENNReal) ∂volume < ⊤)).ne
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hy]
    have hb : ‖testU y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_one.mpr
      simp [testU, abs_of_nonneg bumpFn.nonneg, bumpFn.le_one]
    exact ENNReal.rpow_le_one hb hp.le
  · rw [Set.indicator_of_notMem hy]
    simp [testU, bumpFn_eq_zero_of_one_le (abs_ge_one_of_not_mem_Icc hy)]
    exact hp

private lemma hilbertTransform_testU_eq {x : ℝ} (hx : 2 < x) :
    OMA.S_mo_262378.hilbertTransform testU x =
      (Complex.I * Real.pi)⁻¹ *
        ((∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x - y) ∂volume : ℝ) : ℂ) := by
  have hconst : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ y in {y : ℝ | ε < |x - y|}, testU y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ))) =
        ∫ y in Set.Icc (-1 : ℝ) 1, testU y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ)) := by
    intro ε hε
    rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
      ← integral_indicator measurableSet_Icc]
    congr 1
    ext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have hxy : ε < |x - y| := by
        have h1 : 1 < x - y := by linarith [hy.1, hy.2]
        exact hε.2.trans_le (h1.le.trans (le_abs_self _))
      simp [Set.indicator_of_mem, hy, hxy]
    · simp [Set.indicator_of_notMem hy, testU,
        bumpFn_eq_zero_of_one_le (abs_ge_one_of_not_mem_Icc hy)]
  have htend : Tendsto
      (fun ε => ∫ y in {y : ℝ | ε < |x - y|}, testU y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in Set.Icc (-1 : ℝ) 1, testU y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ)))) :=
    tendsto_const_nhds.congr'
      (Eventually.mono (Ioo_mem_nhdsGT one_pos) fun ε hε => (hconst ε hε).symm)
  rw [OMA.S_mo_262378.hilbertTransform, htend.limUnder_eq]
  have hint : IntegrableOn (fun y : ℝ => bumpFn y / (x - y)) (Set.Icc (-1) 1) volume := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.div bumpFn.continuous.continuousOn
      (continuous_const.sub continuous_id).continuousOn
    intro y hy
    dsimp
    linarith [hy.1, hy.2]
  have heq : (fun y : ℝ => testU y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ))) =
      fun y : ℝ => (Complex.I * Real.pi)⁻¹ • Complex.ofRealCLM (bumpFn y / (x - y)) := by
    ext y
    simp only [testU, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [heq, integral_smul, Complex.ofRealCLM.integral_comp_comm hint]
  simp [smul_eq_mul]

private lemma bumpFn_integral_ge_one :
    (1 : ℝ) ≤ ∫ y in Set.Icc (-1 : ℝ) 1, (bumpFn y : ℝ) ∂volume := by
  have hint1 : IntegrableOn (fun y : ℝ => (bumpFn y : ℝ)) (Set.Icc (-1) 1) volume :=
    bumpFn.continuous.continuousOn.integrableOn_Icc
  have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.Icc (-1) 1 := by
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 : ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (bumpFn y : ℝ) ∂volume ≤
      ∫ y in Set.Icc (-1 : ℝ) 1, (bumpFn y : ℝ) ∂volume :=
    setIntegral_mono_set hint1 (ae_of_all _ fun y => bumpFn.nonneg) (Eventually.of_forall hsub)
  have h2 : ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (bumpFn y : ℝ) ∂volume =
      ∫ _y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    apply bumpFn.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |y| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [h2, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc] at h1
  norm_num at h1
  exact h1

private lemma hilbertTransform_testU_norm_ge {x : ℝ} (hx : 2 < x) :
    1 / (Real.pi * (x + 1)) ≤ ‖OMA.S_mo_262378.hilbertTransform testU x‖ := by
  rw [hilbertTransform_testU_eq hx, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real,
    Real.norm_eq_abs]
  have hint1 : IntegrableOn (fun y : ℝ => bumpFn y / (x + 1)) (Set.Icc (-1) 1) volume := by
    apply ContinuousOn.integrableOn_Icc
    exact bumpFn.continuous.continuousOn.div_const _
  have hint2 : IntegrableOn (fun y : ℝ => bumpFn y / (x - y)) (Set.Icc (-1) 1) volume := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.div bumpFn.continuous.continuousOn
      (continuous_const.sub continuous_id).continuousOn
    intro y hy; dsimp; linarith [hy.1, hy.2]
  have hmono : ∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x + 1) ∂volume ≤
      ∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x - y) ∂volume := by
    apply setIntegral_mono_on hint1 hint2 measurableSet_Icc
    intro y hy
    apply div_le_div_of_nonneg_left bumpFn.nonneg (by linarith [hy.2]) (by linarith [hy.1])
  have hdiv : 1 / (x + 1) ≤ ∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x + 1) ∂volume := by
    rw [integral_div]
    exact div_le_div_of_nonneg_right bumpFn_integral_ge_one (by linarith)
  have hpos : 0 ≤ ∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x - y) ∂volume :=
    le_trans (by positivity) (hdiv.trans hmono)
  rw [abs_of_nonneg hpos]
  calc
    1 / (Real.pi * (x + 1)) = Real.pi⁻¹ * (1 / (x + 1)) := by
      rw [div_eq_mul_inv, one_div, mul_inv]; ring
    _ ≤ Real.pi⁻¹ * ∫ y in Set.Icc (-1 : ℝ) 1, bumpFn y / (x - y) ∂volume :=
      mul_le_mul_of_nonneg_left (hdiv.trans hmono) (by positivity)

private lemma lintegral_inv_add_one_eq_top :
    ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (1 / (x + 1)) ∂volume = ⊤ := by
  rw [eq_top_iff]
  by_contra! hlt
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend (4 * (M : ℝ))
  let t : ℕ → Set ℝ := fun n => Set.Ioo (2 + (n : ℝ)) (2 + (n : ℝ) + 1)
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint t := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hi, hj⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hi.1, hj.2]
  have hsub : (⋃ n ∈ Finset.range N, t n) ⊆ Set.Ioi (2 : ℝ) := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
    rcases hx with ⟨n, _, hn⟩
    exact lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn.1
  have h1 : ∑ n ∈ Finset.range N, ENNReal.ofReal (1 / ((n : ℝ) + 4)) ≤
      ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (1 / (x + 1)) ∂volume := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
    apply Finset.sum_le_sum
    intro n _
    have hvol : ∫⁻ _x in t n, ENNReal.ofReal (1 / ((n : ℝ) + 4)) ∂volume =
        ENNReal.ofReal (1 / ((n : ℝ) + 4)) := by
      simp [t, Real.volume_Ioo]
    rw [← hvol]
    apply setLIntegral_mono' measurableSet_Ioo
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n, hx.1])
      (by linarith [hx.2])
  have hsum_le : (M : ℝ) ≤ ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 4) := by
    have h4 : (1 / 4 : ℝ) * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ≤
        ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hN N le_rfl]
  have hsum_eq : (∑ n ∈ Finset.range N, ENNReal.ofReal (1 / ((n : ℝ) + 4))) =
      ENNReal.ofReal (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 4)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  have hleM : (M : ENNReal) ≤ ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (1 / (x + 1)) ∂volume := by
    calc
      (M : ENNReal) = ENNReal.ofReal (M : ℝ) := by simp
      _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 4)) :=
        ENNReal.ofReal_le_ofReal hsum_le
      _ = ∑ n ∈ Finset.range N, ENNReal.ofReal (1 / ((n : ℝ) + 4)) := hsum_eq.symm
      _ ≤ ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (1 / (x + 1)) ∂volume := h1
  exact not_lt_of_ge hleM hM

private lemma eLpNorm_hilbertTransform_eq_top {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    eLpNorm (OMA.S_mo_262378.hilbertTransform testU) (ENNReal.ofReal q) volume = ⊤ := by
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hq_neTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_neTop, ENNReal.toReal_ofReal hq0.le]
  suffices h : ∫⁻ x, ‖OMA.S_mo_262378.hilbertTransform testU x‖ₑ ^ q ∂volume = ⊤ by
    rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  rw [eq_top_iff]
  have hc : 0 < (1 / Real.pi) ^ q := by positivity
  calc
    ⊤ = ENNReal.ofReal ((1 / Real.pi) ^ q) * ⊤ := (ENNReal.mul_top (by positivity)).symm
    _ = ENNReal.ofReal ((1 / Real.pi) ^ q) *
          ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (1 / (x + 1)) ∂volume := by
        rw [lintegral_inv_add_one_eq_top]
    _ = ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal ((1 / Real.pi) ^ q) *
          ENNReal.ofReal (1 / (x + 1)) ∂volume :=
        (lintegral_const_mul _ (by fun_prop)).symm
    _ ≤ ∫⁻ x in Set.Ioi (2 : ℝ), ‖OMA.S_mo_262378.hilbertTransform testU x‖ₑ ^ q ∂volume := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        have hnorm := hilbertTransform_testU_norm_ge (x := x) hx
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        apply ENNReal.ofReal_le_ofReal
        have hx1 : 1 ≤ x + 1 := by linarith [show (2 : ℝ) < x from hx]
        have hrpow : (x + 1) ^ q ≤ x + 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hx1 hq1.le
        have hstep : (1 / Real.pi) ^ q * (1 / (x + 1)) ≤ (1 / (Real.pi * (x + 1))) ^ q := by
          rw [one_div, one_div, one_div, Real.inv_rpow (by positivity)]
          have hmul : (x + 1) ^ q * Real.pi ^ q ≤ (x + 1) * Real.pi ^ q :=
            mul_le_mul_of_nonneg_right hrpow (by positivity)
          calc
            (Real.pi ^ q)⁻¹ * (x + 1)⁻¹ = ((x + 1) * Real.pi ^ q)⁻¹ := by
              rw [mul_inv, mul_comm]
            _ ≤ ((x + 1) ^ q * Real.pi ^ q)⁻¹ := inv_anti₀ (by positivity) hmul
            _ = (Real.pi * (x + 1))⁻¹ ^ q := by
              rw [Real.inv_rpow (by positivity), Real.mul_rpow Real.pi_pos.le (by linarith),
                mul_comm (Real.pi ^ q)]
        exact hstep.trans (Real.rpow_le_rpow (by positivity) hnorm hq0.le)
    _ ≤ ∫⁻ x, ‖OMA.S_mo_262378.hilbertTransform testU x‖ₑ ^ q ∂volume :=
        setLIntegral_le_lintegral _ _

end MO262378

open MO262378 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262378.main) := by
  rintro ⟨p, q, hp0, _hp1, hq0, hq1, C, _hC, hbound⟩
  have h1 := hbound testU testU_contDiff testU_hasCompactSupport
  rw [eLpNorm_hilbertTransform_eq_top hq0 hq1, top_le_iff] at h1
  have hlt : ENNReal.ofReal C * eLpNorm testU (ENNReal.ofReal p) volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (eLpNorm_testU_lt_top hp0)
  exact hlt.ne h1
