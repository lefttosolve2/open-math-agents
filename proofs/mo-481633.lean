import OMAStatements.S_mo_481633

open MeasureTheory
open scoped ENNReal

section HausdorffHelpers

lemma volume_pi_Icc_eq (n : ℕ) (a b : Fin n → ℝ) :
    volume (Set.pi Set.univ (fun i => Set.Icc (a i) (b i))) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    (Set.pi Set.univ (fun i => Set.Icc (a i) (b i))) = _
  rw [Measure.pi_pi]
  congr 1; ext i
  rw [Real.volume_Icc]

lemma hausdorff_pi_box_pos (n : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < Measure.hausdorffMeasure (n : ℝ)
      (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-r) r)) := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-r) r)
  have hvolQ : 0 < volume Q := by
    rw [volume_pi_Icc_eq n (fun _ => -r) (fun _ => r)]
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) n
  have h2ne0 : (2 : ℝ≥0∞) ^ n ≠ 0 := ENNReal.pow_ne_zero (by norm_num) n
  have h2netop : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hle : volume Q / (2 : ℝ≥0∞) ^ n ≤ Measure.hausdorffMeasure (n : ℝ) Q := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_trans ?_ (le_iSup₂ (f := fun (r₀ : ℝ≥0∞) (_ : 0 < r₀) =>
      ⨅ t : ℕ → Set (Fin n → ℝ), ⨅ (_ : Q ⊆ ⋃ k, t k),
        ⨅ (_ : ∀ k, Metric.ediam (t k) ≤ r₀),
          ∑' k, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (n : ℝ)) 1 zero_lt_one)
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hdiam => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl h2ne0) (Or.inl h2netop), mul_comm, ← ENNReal.tsum_mul_left]
    refine le_trans (measure_mono ht) (le_trans (measure_iUnion_le t) ?_)
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hne : (t k).Nonempty
    · simp only [hne, ciSup_pos]
      rcases hne with ⟨a, ha⟩
      have hne_top : Metric.ediam (t k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam k)
      set R : ℝ := (Metric.ediam (t k)).toReal
      have hR_nonneg : 0 ≤ R := ENNReal.toReal_nonneg
      have hR_eq : ENNReal.ofReal R = Metric.ediam (t k) := ENNReal.ofReal_toReal hne_top
      have hsub : t k ⊆ Set.pi Set.univ (fun i => Set.Icc (a i - R) (a i + R)) := by
        intro x hx i _
        have hdist : dist (x i) (a i) ≤ R := by
          have h1 : edist (x i) (a i) ≤ edist x a := edist_le_pi_edist x a i
          have h2 : edist x a ≤ Metric.ediam (t k) := Metric.edist_le_ediam_of_mem hx ha
          rw [← ENNReal.ofReal_le_ofReal_iff hR_nonneg, hR_eq, ← edist_dist]
          exact h1.trans h2
        rw [Real.dist_eq, abs_le] at hdist
        exact ⟨by linarith, by linarith⟩
      calc
        volume (t k) ≤ volume (Set.pi Set.univ (fun i => Set.Icc (a i - R) (a i + R))) :=
          measure_mono hsub
        _ = (ENNReal.ofReal (2 * R)) ^ n := by
          rw [volume_pi_Icc_eq n (fun i => a i - R) (fun i => a i + R)]
          simp [← two_mul]
        _ = (2 : ℝ≥0∞) ^ n * Metric.ediam (t k) ^ (n : ℝ) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat, hR_eq,
            ENNReal.rpow_natCast]
    · simp only [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, zero_le]
  exact lt_of_lt_of_le (ENNReal.div_pos hvolQ.ne' h2netop) hle

lemma hausdorff_cube_zero (m : ℕ) :
    Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ)
      (Set.pi Set.univ (fun _ : Fin m => Set.Icc (-1 : ℝ) 1)) = 0 := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_eq_bot.mpr fun r hr => ?_
  rw [ENNReal.bot_eq_zero, ← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨N₁, hN₁⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  have hε_pos : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m :=
    ENNReal.div_pos hε_pos.ne' (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  obtain ⟨N₂, hN₂⟩ := ENNReal.exists_inv_nat_lt hε2.ne'
  let N : ℕ := max 1 (max N₁ N₂)
  have hN_pos : 0 < N := by positivity
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN1_le : (N₁ : ℝ≥0∞) ≤ N := Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
  have hN2_le : (N₂ : ℝ≥0∞) ≤ N := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  have hNr : (N : ℝ≥0∞)⁻¹ ≤ r := le_trans (ENNReal.inv_le_inv.mpr hN1_le) hN₁.le
  have hNε : (2 : ℝ≥0∞) ^ m * (N : ℝ≥0∞)⁻¹ ≤ ε := by
    have hinv : (N : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m :=
      le_trans (ENNReal.inv_le_inv.mpr hN2_le) hN₂.le
    calc
      (2 : ℝ≥0∞) ^ m * (N : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞) ^ m * ((ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m) :=
        mul_le_mul_of_nonneg_left hinv zero_le
      _ = ε := ENNReal.mul_div_cancel (ENNReal.pow_ne_zero (by norm_num) m)
        (ENNReal.pow_ne_top (by norm_num))
  let subcube (c : Fin m → Fin (2 * N)) : Set (Fin m → ℝ) :=
    Set.pi Set.univ (fun i => Set.Icc (-1 + (c i : ℝ) / N) (-1 + ((c i : ℝ) + 1) / N))
  let eqv := Fintype.equivFin (Fin m → Fin (2 * N))
  let card := Fintype.card (Fin m → Fin (2 * N))
  let t : ℕ → Set (Fin m → ℝ) := fun k =>
    if hk : k < card then subcube (eqv.symm ⟨k, hk⟩) else ∅
  have hcov : K ⊆ ⋃ k, t k := by
    intro x hx
    have hci : ∀ i : Fin m, ∃ j : Fin (2 * N),
        x i ∈ Set.Icc (-1 + (j : ℝ) / N) (-1 + ((j : ℝ) + 1) / N) := by
      intro i
      have hxi := hx i (Set.mem_univ i)
      have h0 : 0 ≤ (x i + 1) * N := mul_nonneg (by linarith [hxi.1]) hN_real.le
      let jnat : ℕ := min (2 * N - 1) (Nat.floor ((x i + 1) * N))
      have hj_lt : jnat < 2 * N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)
      refine ⟨⟨jnat, hj_lt⟩, ?_⟩
      by_cases hfl : Nat.floor ((x i + 1) * N) ≤ 2 * N - 1
      · have hj : jnat = Nat.floor ((x i + 1) * N) := min_eq_right hfl
        change -1 + (jnat : ℝ) / N ≤ x i ∧ x i ≤ -1 + ((jnat : ℝ) + 1) / N
        rw [hj]
        have h1 : (Nat.floor ((x i + 1) * N) : ℝ) ≤ (x i + 1) * N := Nat.floor_le h0
        have h2 : (x i + 1) * N < (Nat.floor ((x i + 1) * N) : ℝ) + 1 := Nat.lt_floor_add_one _
        constructor
        · have := (div_le_iff₀ hN_real).mpr h1; linarith
        · have := (lt_div_iff₀ hN_real).mpr h2; linarith
      · have hfl2 : 2 * N ≤ Nat.floor ((x i + 1) * N) := by omega
        have h2N : (2 * N : ℝ) ≤ (Nat.floor ((x i + 1) * N) : ℝ) := by exact_mod_cast hfl2
        have h1 : (Nat.floor ((x i + 1) * N) : ℝ) ≤ (x i + 1) * N := Nat.floor_le h0
        have hxeq : x i = 1 := by
          have : (2 * N : ℝ) ≤ (x i + 1) * N := h2N.trans h1
          nlinarith [hxi.2]
        have hj : jnat = 2 * N - 1 := min_eq_left (by omega)
        change -1 + (jnat : ℝ) / N ≤ x i ∧ x i ≤ -1 + ((jnat : ℝ) + 1) / N
        rw [hj, hxeq]
        have hsub : ((2 * N - 1 : ℕ) : ℝ) = (2 * N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hsub]
        constructor
        · have : ((2 * N : ℝ) - 1) / N ≤ 2 := by rw [div_le_iff₀ hN_real]; linarith
          linarith
        · have : ((2 * N : ℝ) - 1 + 1) / N = 2 := by field_simp; ring
          linarith
    choose c hc using hci
    refine Set.mem_iUnion.mpr ⟨(eqv c).1, ?_⟩
    have hlt : (eqv c).1 < card := (eqv c).2
    simp only [t, dif_pos hlt]
    have heq : eqv.symm ⟨(eqv c).1, hlt⟩ = c := eqv.symm_apply_apply c
    rw [heq]
    intro i _
    exact hc i
  have hdiam_sub : ∀ c : Fin m → Fin (2 * N), Metric.ediam (subcube c) ≤ (N : ℝ≥0∞)⁻¹ := by
    intro c
    refine Metric.ediam_le_iff.mpr fun a ha b hb => ?_
    have hinv_eq : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hN_real, ENNReal.ofReal_natCast]
    rw [edist_dist, hinv_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have hai := ha i (Set.mem_univ i)
    have hbi := hb i (Set.mem_univ i)
    rw [Real.dist_eq, abs_le]
    have hlen : (-1 + ((c i : ℝ) + 1) / N) - (-1 + (c i : ℝ) / N) = 1 / N := by ring
    exact ⟨by linarith [hai.1, hbi.2, hlen], by linarith [hai.2, hbi.1, hlen]⟩
  have hdiam_t : ∀ k, Metric.ediam (t k) ≤ r := by
    intro k
    by_cases hk : k < card
    · simp only [t, hk, ↓reduceDIte]
      exact (hdiam_sub _).trans hNr
    · simp only [t, hk, ↓reduceDIte, Metric.ediam_empty, zero_le]
  refine iInf₂_le_of_le t hcov (iInf_le_of_le hdiam_t ?_)
  have htsum :
      (∑' k, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ ((m + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range card, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ ((m + 1 : ℕ) : ℝ) := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    have hemp : t k = ∅ := by simp [t, not_lt.mpr hk]
    simp [hemp]
  rw [htsum]
  calc
    ∑ k ∈ Finset.range card, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ ((m + 1 : ℕ) : ℝ)
        ≤ ∑ _ ∈ Finset.range card, ((N : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          refine iSup_le fun _ => ?_
          rw [ENNReal.rpow_natCast]
          have htk : Metric.ediam (t k) ≤ (N : ℝ≥0∞)⁻¹ := by
            simp only [t, hk, ↓reduceDIte]
            exact hdiam_sub _
          exact pow_le_pow_left' htk (m + 1)
    _ = (card : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (2 : ℝ≥0∞) ^ m * ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) ^ m * (N : ℝ≥0∞)⁻¹ := by
          have hcard : card = (2 * N) ^ m := by
            simp [card, Fintype.card_fin]
          rw [hcard, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ, mul_pow]
          ring
    _ = (2 : ℝ≥0∞) ^ m * (N : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N),
            one_pow, mul_one]
    _ ≤ ε := hNε

end HausdorffHelpers

section SmoothAbs

noncomputable def smoothAbsDeriv (τ t : ℝ) : ℝ :=
  Real.smoothTransition (t / τ) - Real.smoothTransition (-t / τ)

noncomputable def smoothAbs (τ t : ℝ) : ℝ :=
  τ + ∫ u in (-τ)..t, smoothAbsDeriv τ u

lemma smoothAbsDeriv_contDiff (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothAbsDeriv τ) := by
  unfold smoothAbsDeriv
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const τ)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const τ))

lemma smoothAbsDeriv_odd (τ t : ℝ) : smoothAbsDeriv τ (-t) = -smoothAbsDeriv τ t := by
  unfold smoothAbsDeriv
  simp only [neg_neg]
  ring

lemma smoothAbsDeriv_abs_le_one (τ t : ℝ) : |smoothAbsDeriv τ t| ≤ 1 := by
  unfold smoothAbsDeriv
  rw [abs_le]
  have h1 := Real.smoothTransition.nonneg (t / τ)
  have h2 := Real.smoothTransition.le_one (t / τ)
  have h3 := Real.smoothTransition.nonneg (-t / τ)
  have h4 := Real.smoothTransition.le_one (-t / τ)
  exact ⟨by linarith, by linarith⟩

lemma smoothAbsDeriv_monotone {τ : ℝ} (hτ : 0 < τ) : Monotone (smoothAbsDeriv τ) := by
  intro a b hab
  unfold smoothAbsDeriv
  have h1 : Real.smoothTransition (a / τ) ≤ Real.smoothTransition (b / τ) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hτ.le)
  have h2 : Real.smoothTransition (-b / τ) ≤ Real.smoothTransition (-a / τ) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (neg_le_neg hab) hτ.le)
  linarith

lemma smoothAbs_hasDerivAt (τ t : ℝ) : HasDerivAt (smoothAbs τ) (smoothAbsDeriv τ t) t := by
  unfold smoothAbs
  have hc : Continuous (smoothAbsDeriv τ) := (smoothAbsDeriv_contDiff τ).continuous
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.const_add τ

lemma smoothAbs_contDiff (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs τ) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
      (smoothAbs_hasDerivAt τ t).continuousAt)
  | succ k _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (smoothAbs_hasDerivAt τ t).differentiableAt, fun h => by simp at h, ?_⟩
    have hderiv : deriv (smoothAbs τ) = smoothAbsDeriv τ :=
      funext fun t => (smoothAbs_hasDerivAt τ t).deriv
    rw [hderiv]
    exact (smoothAbsDeriv_contDiff τ).of_le (WithTop.coe_le_coe.mpr le_top)

lemma smoothAbs_eq_neg {τ t : ℝ} (hτ : 0 < τ) (ht : t ≤ -τ) : smoothAbs τ t = -t := by
  unfold smoothAbs
  have hval : ∀ u ∈ Set.uIcc (-τ) t, smoothAbsDeriv τ u = -1 := by
    intro u hu
    rw [Set.uIcc_of_ge ht] at hu
    unfold smoothAbsDeriv
    have h1 : u / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hτ.le
    have h2 : 1 ≤ -u / τ := (one_le_div hτ).mpr (by linarith [hu.2])
    rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.one_of_one_le h2]
    ring
  rw [intervalIntegral.integral_congr hval, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma smoothAbs_eq_pos {τ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) : smoothAbs τ t = t := by
  unfold smoothAbs
  have hc : Continuous (smoothAbsDeriv τ) := (smoothAbsDeriv_contDiff τ).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-τ) τ)
    (hc.intervalIntegrable τ t)]
  have hodd : ∫ u in (-τ)..τ, smoothAbsDeriv τ u = 0 := by
    have hsub := intervalIntegral.integral_comp_neg (f := smoothAbsDeriv τ) (a := -τ) (b := τ)
    simp only [neg_neg] at hsub
    have hneg : ∫ u in τ..(-τ), smoothAbsDeriv τ u = -∫ u in (-τ)..τ, smoothAbsDeriv τ u :=
      intervalIntegral.integral_symm _ _
    have hodd' : (∫ u in (-τ)..τ, smoothAbsDeriv τ (-u)) = -∫ u in (-τ)..τ, smoothAbsDeriv τ u := by
      simp_rw [smoothAbsDeriv_odd]
      exact intervalIntegral.integral_neg
    linarith
  have hval : ∀ u ∈ Set.uIcc τ t, smoothAbsDeriv τ u = 1 := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    unfold smoothAbsDeriv
    have h1 : 1 ≤ u / τ := (one_le_div hτ).mpr hu.1
    have h2 : -u / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) hτ.le
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
    ring
  rw [hodd, zero_add, intervalIntegral.integral_congr hval, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

lemma smoothAbsDeriv_deriv_nonneg {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    0 ≤ deriv (smoothAbsDeriv τ) t :=
  (smoothAbsDeriv_monotone hτ).deriv_nonneg

end SmoothAbs

section ImplicitA

noncomputable def rFun (θ v : ℝ) : ℝ :=
  Real.sqrt (v ^ 2 + ((1 / 2 : ℝ) / Real.sin θ) ^ 2)

noncomputable def GFun (p : ℝ × ℝ) : ℝ :=
  p.2 * (Real.sin (rFun p.1 p.2) / rFun p.1 p.2) * Real.sin p.1 -
    Real.cos (rFun p.1 p.2) * Real.cos p.1

noncomputable def ΦFun (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, GFun p)

lemma rFun_p0 : rFun (Real.pi / 2) 0 = 1 / 2 := by
  unfold rFun
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sin_pi_div_two,
    div_one, zero_add]
  rw [Real.sqrt_sq (by norm_num)]

lemma rFun_hasFDerivAt_p0 :
    HasFDerivAt (fun p : ℝ × ℝ => rFun p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      ((Real.pi / 2, 0) : ℝ × ℝ) := by
  have hs : HasDerivAt Real.sin (Real.cos (Real.pi / 2)) (Real.pi / 2) :=
    Real.hasDerivAt_sin (Real.pi / 2)
  have hdiv := (hasDerivAt_const (Real.pi / 2) (1 / 2 : ℝ)).div hs (by simp)
  have hsq := hdiv.pow 2
  have h1 : HasDerivAt (fun θ : ℝ => ((1 / 2 : ℝ) / Real.sin θ) ^ 2) 0 (Real.pi / 2) := by
    refine hsq.congr_deriv ?_
    simp [Real.cos_pi_div_two]
  have h2 : HasDerivAt (fun v : ℝ => v ^ 2) 0 (0 : ℝ) := by
    refine (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv ?_
    simp
  have ha := h2.comp_hasFDerivAt ((Real.pi / 2, 0) : ℝ × ℝ)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hb := h1.comp_hasFDerivAt ((Real.pi / 2, 0) : ℝ × ℝ)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hsum : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2 + ((1 / 2 : ℝ) / Real.sin p.1) ^ 2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) ((Real.pi / 2, 0) : ℝ × ℝ) := by
    refine (ha.add hb).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p => by simp
  have hpos : (0 : ℝ) ^ 2 + ((1 / 2 : ℝ) / Real.sin (Real.pi / 2)) ^ 2 ≠ 0 := by simp
  refine (hsum.sqrt hpos).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun p => by simp

lemma GFun_hasFDerivAt_p0 :
    HasFDerivAt GFun
      (Real.cos (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * Real.sin (1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((Real.pi / 2, 0) : ℝ × ℝ) := by
  let p0 : ℝ × ℝ := (Real.pi / 2, 0)
  have hr0 : rFun (Real.pi / 2) 0 = 1 / 2 := rFun_p0
  have hsinc_d : ∃ s', HasDerivAt (fun t : ℝ => Real.sin t / t) s' (1 / 2 : ℝ) :=
    ⟨_, (Real.hasDerivAt_sin (1 / 2 : ℝ)).div (hasDerivAt_id (1 / 2 : ℝ)) (by norm_num)⟩
  obtain ⟨s', hs'⟩ := hsinc_d
  have hr_sinc : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (rFun p.1 p.2) / rFun p.1 p.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) p0 := by
    rw [← hr0] at hs'
    refine (hs'.comp_hasFDerivAt p0 rFun_hasFDerivAt_p0).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p => by simp
  have hsin1 := (Real.hasDerivAt_sin (Real.pi / 2)).comp_hasFDerivAt p0
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hq_deriv := hr_sinc.mul hsin1
  have hterm1_raw := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).mul hq_deriv
  have hterm1 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * (Real.sin (rFun p.1 p.2) / rFun p.1 p.2) * Real.sin p.1)
      ((2 * Real.sin (1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by
    have hfun : (fun p : ℝ × ℝ => p.2 * (Real.sin (rFun p.1 p.2) / rFun p.1 p.2) * Real.sin p.1) =
        (fun p : ℝ × ℝ => p.2 * ((Real.sin (rFun p.1 p.2) / rFun p.1 p.2) * Real.sin p.1)) := by
      ext p; ring
    rw [hfun]
    refine hterm1_raw.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [p0, hr0, Real.sin_pi_div_two]
    left; ring
  have hcos_r := (Real.hasDerivAt_cos (rFun (Real.pi / 2) 0)).comp_hasFDerivAt p0
    rFun_hasFDerivAt_p0
  have hcos1 := (Real.hasDerivAt_cos (Real.pi / 2)).comp_hasFDerivAt p0
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hterm2_raw := hcos_r.mul hcos1
  have hterm2 : HasFDerivAt (fun p : ℝ × ℝ => Real.cos (rFun p.1 p.2) * Real.cos p.1)
      ((-Real.cos (1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p0 := by
    refine hterm2_raw.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [p0, hr0, Real.sin_pi_div_two]
  refine (hterm1.sub hterm2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p => ?_
  simp [sub_eq_add_neg, add_comm]

lemma ΦFun_contDiffAt_p0 : ContDiffAt ℝ (⊤ : ℕ∞) ΦFun ((Real.pi / 2, 0) : ℝ × ℝ) := by
  let p0 : ℝ × ℝ := (Real.pi / 2, 0)
  have hr_pos : 0 < (0 : ℝ) ^ 2 + ((1 / 2 : ℝ) / Real.sin (Real.pi / 2)) ^ 2 := by
    simp
  have hsin_ne : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hsin_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin p.1) p0 :=
    (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).sin
  have hcos_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos p.1) p0 :=
    (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).cos
  have hinner : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.2 ^ 2 + ((1 / 2 : ℝ) / Real.sin p.1) ^ 2) p0 :=
    ((contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).pow 2).add
      ((contDiffAt_const.div hsin_cd hsin_ne).pow 2)
  have hr_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => rFun p.1 p.2) p0 :=
    hinner.sqrt hr_pos.ne'
  have hr_ne : rFun (Real.pi / 2) 0 ≠ 0 := by rw [rFun_p0]; norm_num
  have hsin_r : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin (rFun p.1 p.2)) p0 :=
    hr_cd.sin
  have hcos_r : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos (rFun p.1 p.2)) p0 :=
    hr_cd.cos
  have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) GFun p0 :=
    (((contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).mul (hsin_r.div hr_cd hr_ne)).mul
      hsin_cd).sub (hcos_r.mul hcos_cd)
  exact (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).prodMk hG_cd

lemma sin_half_pos : 0 < Real.sin (1 / 2 : ℝ) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

noncomputable def DΦ_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.cos (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.sin (1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def DΦ_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / (2 * Real.sin (1 / 2 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def DΦ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse DΦ_lin DΦ_inv
    (fun p => by
      have hsin_ne : Real.sin (1 / 2 : ℝ) ≠ 0 := sin_half_pos.ne'
      ext <;> (simp [DΦ_lin, DΦ_inv]; try (field_simp [hsin_ne]; ring)))
    (fun p => by
      have hsin_ne : Real.sin (1 / 2 : ℝ) ≠ 0 := sin_half_pos.ne'
      ext <;> (simp [DΦ_lin, DΦ_inv]; try (field_simp [hsin_ne]; ring)))

lemma ΦFun_hasFDerivAt_p0 : HasFDerivAt ΦFun (DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((Real.pi / 2, 0) : ℝ × ℝ) :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk GFun_hasFDerivAt_p0

lemma ΦFun_hasStrictFDerivAt_p0 :
    HasStrictFDerivAt ΦFun (DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((Real.pi / 2, 0) : ℝ × ℝ) := by
  have hs := ΦFun_contDiffAt_p0.hasStrictFDerivAt (by simp)
  rw [← hs.hasFDerivAt.unique ΦFun_hasFDerivAt_p0]
  exact hs

noncomputable def Φ_inv : (ℝ × ℝ) → (ℝ × ℝ) :=
  (ΦFun_hasStrictFDerivAt_p0.toOpenPartialHomeomorph ΦFun).symm

noncomputable def vFun (θ : ℝ) : ℝ := (Φ_inv (θ, 0)).2

noncomputable def AFun (θ : ℝ) : ℝ := ∫ t in (Real.pi / 2)..θ, vFun t

lemma ΦFun_p0 : ΦFun ((Real.pi / 2, 0) : ℝ × ℝ) = ((Real.pi / 2, 0) : ℝ × ℝ) := by
  simp [ΦFun, GFun, Real.cos_pi_div_two]

lemma Φ_inv_right_inv : ∀ᶠ q in nhds ((Real.pi / 2, 0) : ℝ × ℝ), ΦFun (Φ_inv q) = q := by
  have hev := ΦFun_hasStrictFDerivAt_p0.eventually_right_inverse
  rw [ΦFun_p0] at hev
  exact hev

lemma Φ_inv_p0 : Φ_inv ((Real.pi / 2, 0) : ℝ × ℝ) = ((Real.pi / 2, 0) : ℝ × ℝ) := by
  let e := ΦFun_hasStrictFDerivAt_p0.toOpenPartialHomeomorph ΦFun
  have h := e.left_inv ΦFun_hasStrictFDerivAt_p0.mem_toOpenPartialHomeomorph_source
  simpa [e, Φ_inv, ΦFun_p0] using h

lemma vFun_p0 : vFun (Real.pi / 2) = 0 := by
  simp [vFun, Φ_inv_p0]

lemma Φ_inv_continuousAt_p0 : ContinuousAt Φ_inv ((Real.pi / 2, 0) : ℝ × ℝ) := by
  let e := ΦFun_hasStrictFDerivAt_p0.toOpenPartialHomeomorph ΦFun
  have hmem : ((Real.pi / 2, 0) : ℝ × ℝ) ∈ e.target := by
    rw [← ΦFun_p0]
    exact e.map_source ΦFun_hasStrictFDerivAt_p0.mem_toOpenPartialHomeomorph_source
  exact e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hmem)

lemma GFun_vFun_eventually : ∀ᶠ θ in nhds (Real.pi / 2), GFun (θ, vFun θ) = 0 := by
  have hcont : ContinuousAt (fun θ : ℝ => (θ, (0 : ℝ))) (Real.pi / 2) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hcont.eventually Φ_inv_right_inv] with θ hθ
  have h1 : (Φ_inv (θ, 0)).1 = θ := congrArg Prod.fst hθ
  have h2 : GFun (Φ_inv (θ, 0)) = 0 := congrArg Prod.snd hθ
  have heq : Φ_inv (θ, 0) = (θ, vFun θ) := Prod.ext h1 rfl
  rwa [← heq]

lemma vFun_hasDerivAt_p0 :
    HasDerivAt vFun (-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) (Real.pi / 2) := by
  have hc : ContinuousAt Φ_inv (ΦFun ((Real.pi / 2, 0) : ℝ × ℝ)) := by
    rw [ΦFun_p0]; exact Φ_inv_continuousAt_p0
  have hrt : ∀ᶠ q in nhds (ΦFun ((Real.pi / 2, 0) : ℝ × ℝ)), ΦFun (Φ_inv q) = q := by
    rw [ΦFun_p0]; exact Φ_inv_right_inv
  have hΦ : HasFDerivAt ΦFun (DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (Φ_inv (ΦFun ((Real.pi / 2, 0) : ℝ × ℝ))) := by
    rw [ΦFun_p0, Φ_inv_p0]; exact ΦFun_hasStrictFDerivAt_p0.hasFDerivAt
  have hΦ_inv_at : HasFDerivAt Φ_inv (DΦ.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((Real.pi / 2, 0) : ℝ × ℝ) := by
    rw [← ΦFun_p0]
    exact hΦ.of_local_left_inverse hc hrt
  have hline : HasDerivAt (fun θ : ℝ => (θ, (0 : ℝ))) (1, 0) (Real.pi / 2) :=
    (hasDerivAt_id (Real.pi / 2)).prodMk (hasDerivAt_const (Real.pi / 2) 0)
  have hcomp := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := Φ_inv ((Real.pi / 2, 0) : ℝ × ℝ))).comp_hasDerivAt
    (Real.pi / 2) (hΦ_inv_at.comp_hasDerivAt (Real.pi / 2) hline)
  refine hcomp.congr_deriv ?_
  simp [DΦ, DΦ_inv]; ring

lemma AFun_p0 : AFun (Real.pi / 2) = 0 := by
  simp [AFun]

lemma GFun_contDiffOn_strip :
    ContDiffOn ℝ (⊤ : ℕ∞) GFun {p : ℝ × ℝ | Real.pi / 4 < p.1 ∧ p.1 < 3 * Real.pi / 4} := by
  intro p hp
  have hsin_pos : 0 < Real.sin p.1 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1, Real.pi_pos]) (by linarith [hp.2, Real.pi_pos])
  have hr_inner_pos : 0 < p.2 ^ 2 + ((1 / 2 : ℝ) / Real.sin p.1) ^ 2 := by positivity
  have hsin_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.sin q.1) p :=
    (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sin
  have hcos_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.cos q.1) p :=
    (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).cos
  have hinner : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => q.2 ^ 2 + ((1 / 2 : ℝ) / Real.sin q.1) ^ 2) p :=
    ((contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).add
      ((contDiffAt_const.div hsin_cd hsin_pos.ne').pow 2)
  have hr_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => rFun q.1 q.2) p :=
    hinner.sqrt hr_inner_pos.ne'
  have hr_ne : rFun p.1 p.2 ≠ 0 := (Real.sqrt_pos.mpr hr_inner_pos).ne'
  have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) GFun p :=
    (((contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
      (hr_cd.sin.div hr_cd hr_ne)).mul hsin_cd).sub (hr_cd.cos.mul hcos_cd)
  exact hG_cd.contDiffWithinAt

lemma AFun_eventually_contDiff :
    ∃ ρ > 0, ContDiffOn ℝ (⊤ : ℕ∞) AFun (Metric.ball (Real.pi / 2) ρ) ∧
      ∀ θ ∈ Metric.ball (Real.pi / 2) ρ, HasDerivAt AFun (vFun θ) θ ∧ GFun (θ, vFun θ) = 0 := by
  let U0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.pi / 4 < p.1 ∧ p.1 < 3 * Real.pi / 4}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  let g1 : (ℝ × ℝ) → ℝ := fun p => fderiv ℝ GFun p (1, 0)
  let g2 : (ℝ × ℝ) → ℝ := fun p => fderiv ℝ GFun p (0, 1)
  have hfd_U0 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ GFun) U0 := by
    have hsub : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq (by simp)
    exact (GFun_contDiffOn_strip.fderivWithin hU0_open.uniqueDiffOn hsub).congr
      fun p hp => (fderivWithin_of_isOpen hU0_open hp).symm
  have hg1_cd : ContDiffOn ℝ (⊤ : ℕ∞) g1 U0 := hfd_U0.clm_apply contDiffOn_const
  have hg2_cd : ContDiffOn ℝ (⊤ : ℕ∞) g2 U0 := hfd_U0.clm_apply contDiffOn_const
  let e := ΦFun_hasStrictFDerivAt_p0.toOpenPartialHomeomorph ΦFun
  have hp0_U0 : ((Real.pi / 2, 0) : ℝ × ℝ) ∈ U0 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hg2_p0 : g2 (Real.pi / 2, 0) = 2 * Real.sin (1 / 2 : ℝ) := by
    simp [g2, GFun_hasFDerivAt_p0.fderiv]
  have htarget_nhds : e.target ∈ nhds ((Real.pi / 2, 0) : ℝ × ℝ) := by
    rw [← ΦFun_p0]
    exact e.open_target.mem_nhds (e.map_source ΦFun_hasStrictFDerivAt_p0.mem_toOpenPartialHomeomorph_source)
  have hv_cont_p0 : ContinuousAt vFun (Real.pi / 2) := by
    have h0 : ContinuousAt (fun θ : ℝ => (θ, (0 : ℝ))) (Real.pi / 2) :=
      continuousAt_id.prodMk continuousAt_const
    exact continuousAt_snd.comp (ContinuousAt.comp (g := Φ_inv) (f := fun θ : ℝ => (θ, (0 : ℝ)))
      Φ_inv_continuousAt_p0 h0)
  have hev_all : ∀ᶠ θ in nhds (Real.pi / 2),
      (θ, (0 : ℝ)) ∈ e.target ∧ (θ, vFun θ) ∈ U0 ∧ 0 < g2 (θ, vFun θ) := by
    have hcont0 : ContinuousAt (fun θ : ℝ => (θ, (0 : ℝ))) (Real.pi / 2) :=
      continuousAt_id.prodMk continuousAt_const
    have hcontv : ContinuousAt (fun θ : ℝ => (θ, vFun θ)) (Real.pi / 2) :=
      continuousAt_id.prodMk hv_cont_p0
    refine (hcont0.eventually htarget_nhds).and ((hcontv.eventually (hU0_open.mem_nhds (by
      simpa [vFun_p0] using hp0_U0))).and ?_)
    have hg2_cont : ContinuousAt (fun θ : ℝ => g2 (θ, vFun θ)) (Real.pi / 2) := by
      have hg2_at : ContinuousAt g2 ((Real.pi / 2, 0) : ℝ × ℝ) :=
        hg2_cd.continuousOn.continuousAt (hU0_open.mem_nhds hp0_U0)
      rw [← vFun_p0] at hg2_at
      exact ContinuousAt.comp (g := g2) (f := fun θ : ℝ => (θ, vFun θ)) hg2_at hcontv
    have hpos0 : 0 < g2 (Real.pi / 2, vFun (Real.pi / 2)) := by
      rw [vFun_p0, hg2_p0]; exact mul_pos two_pos sin_half_pos
    exact hg2_cont.eventually (Ioi_mem_nhds hpos0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let B := Metric.ball (Real.pi / 2) ρ
  have hv_cont : ContinuousOn vFun B := by
    have h0 : ContinuousOn (fun θ : ℝ => (θ, (0 : ℝ))) B :=
      continuousOn_id.prodMk continuousOn_const
    have he_cont : ContinuousOn e.symm e.target := e.continuousOn_symm
    have hmap : Set.MapsTo (fun θ : ℝ => (θ, (0 : ℝ))) B e.target := fun θ hθ => (hball hθ).1
    exact continuousOn_snd.comp (he_cont.comp h0 hmap) (Set.mapsTo_univ _ _)
  have hG_eq : ∀ θ ∈ B, GFun (θ, vFun θ) = 0 := by
    intro θ hθ
    have hrt := e.right_inv (hball hθ).1
    have h1 : (e.symm (θ, 0)).1 = θ := congrArg Prod.fst hrt
    have h2 : GFun (e.symm (θ, 0)) = 0 := congrArg Prod.snd hrt
    have heq : e.symm (θ, 0) = (θ, vFun θ) := Prod.ext h1 rfl
    rwa [← heq]
  have hv_deriv : ∀ θ ∈ B, HasDerivAt vFun (-g1 (θ, vFun θ) / g2 (θ, vFun θ)) θ := by
    intro θ hθ
    have hU := (hball hθ).2.1
    have hg2_pos := (hball hθ).2.2
    have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) GFun (θ, vFun θ) :=
      GFun_contDiffOn_strip.contDiffAt (hU0_open.mem_nhds hU)
    have hG_diff : DifferentiableAt ℝ GFun (θ, vFun θ) := hG_at.differentiableAt (by simp)
    have hΦ_at : HasFDerivAt ΦFun
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ GFun (θ, vFun θ))) (θ, vFun θ) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk hG_diff.hasFDerivAt
    let D_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ GFun (θ, vFun θ))
    let D_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(g1 (θ, vFun θ) / g2 (θ, vFun θ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / g2 (θ, vFun θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hfg_eq : ∀ u w : ℝ, fderiv ℝ GFun (θ, vFun θ) (u, w) = u * g1 (θ, vFun θ) + w * g2 (θ, vFun θ) := by
      intro u w
      have hdecomp : (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let D_eqv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse D_lin D_inv
        (fun p => by
          ext <;> (simp [D_lin, D_inv, hfg_eq]; try (field_simp [hg2_pos.ne']; try ring)))
        (fun p => by
          ext <;> (simp [D_lin, D_inv, hfg_eq]; try (field_simp [hg2_pos.ne']; try ring)))
    have hΦ_eqv : HasFDerivAt ΦFun (D_eqv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, vFun θ) := hΦ_at
    have hrt_nhds : ∀ᶠ q in nhds (θ, (0 : ℝ)), ΦFun (Φ_inv q) = q := by
      filter_upwards [e.open_target.mem_nhds (hball hθ).1] with q hq
      exact e.right_inv hq
    have hinv_cont : ContinuousAt Φ_inv (θ, (0 : ℝ)) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hball hθ).1)
    have hinv_p : Φ_inv (θ, (0 : ℝ)) = (θ, vFun θ) := by
      have hrt := e.right_inv (hball hθ).1
      have hfst : (Φ_inv (θ, (0 : ℝ))).1 = θ := by
        simpa [e, ΦFun, Φ_inv] using congrArg Prod.fst hrt
      exact Prod.ext hfst rfl
    have hΦ_inv_at : HasFDerivAt Φ_inv (D_eqv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, (0 : ℝ)) := by
      rw [← hinv_p] at hΦ_eqv
      exact hΦ_eqv.of_local_left_inverse hinv_cont (by simpa [hinv_p] using hrt_nhds)
    have hline : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0)
    have hv_at := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := Φ_inv (θ, (0 : ℝ)))).comp_hasDerivAt θ
      (hΦ_inv_at.comp_hasDerivAt θ hline)
    refine hv_at.congr_deriv ?_
    simp [D_eqv, D_inv]; ring
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) vFun B := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hv_cont
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt]
      · intro θ hθ
        refine ⟨B, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hθ),
          fun h => by simp at h, ?_⟩
        let f' : ℝ → ℝ →L[ℝ] ℝ := fun t =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-g1 (t, vFun t) / g2 (t, vFun t))
        refine ⟨f', fun t ht => (hv_deriv t ht).hasFDerivAt.hasFDerivWithinAt, ?_⟩
        have hmap : Set.MapsTo (fun t : ℝ => (t, vFun t)) B U0 := fun t ht => (hball ht).2.1
        have hpair_cd : ContDiffOn ℝ (k : ℕ) (fun t : ℝ => (t, vFun t)) B :=
          contDiffOn_id.prodMk ih
        have hg1_B : ContDiffOn ℝ (k : ℕ) (fun t : ℝ => g1 (t, vFun t)) B :=
          (hg1_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp hpair_cd hmap
        have hg2_B : ContDiffOn ℝ (k : ℕ) (fun t : ℝ => g2 (t, vFun t)) B :=
          (hg2_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp hpair_cd hmap
        have hquot : ContDiffOn ℝ (k : ℕ) (fun t : ℝ => -g1 (t, vFun t) / g2 (t, vFun t)) B :=
          hg1_B.neg.div hg2_B fun t ht => (hball ht).2.2.ne'
        exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn hquot)
      · simp
  have hA_deriv : ∀ θ ∈ B, HasDerivAt AFun (vFun θ) θ := by
    intro θ hθ
    have hball_mem : Set.uIcc (Real.pi / 2) θ ⊆ B := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq] at hθ ⊢
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at hθ ⊢ <;> constructor <;> linarith
    have hint : IntervalIntegrable vFun volume (Real.pi / 2) θ :=
      (hv_cont.mono hball_mem).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter vFun (nhds θ) volume :=
      ContinuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball hv_cont θ hθ
    exact intervalIntegral.integral_hasDerivAt_right hint hsm
      (hv_cont.continuousAt (Metric.isOpen_ball.mem_nhds hθ))
  refine ⟨ρ, hρ, ?_, fun θ hθ => ⟨hA_deriv θ hθ, hG_eq θ hθ⟩⟩
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun θ hθ => (hA_deriv θ hθ).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt]
    · intro θ hθ
      refine ⟨B, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hθ),
        fun h => by simp at h, ?_⟩
      let f' : ℝ → ℝ →L[ℝ] ℝ := fun t => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vFun t)
      refine ⟨f', fun t ht => (hA_deriv t ht).hasFDerivAt.hasFDerivWithinAt, ?_⟩
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
        (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)))
    · simp

end ImplicitA

section LocalGeometry

noncomputable def projF_lin (d : ℕ) (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) where
  toFun x := WithLp.toLp 2 (fun i : Fin (d - 1) => x ⟨i.1 + 1, by omega⟩)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

noncomputable def projF (d : ℕ) (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (projF_lin d hd).toContinuousLinearMap

lemma projF_apply (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    projF d hd x i = x ⟨i.val + 1, by omega⟩ := rfl

lemma projF_norm_le (d : ℕ) (hd : 3 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖projF d hd v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have h1 : (∑ i : Fin (d - 1), ‖(projF d hd v) i‖ ^ 2) =
      ∑ i : Fin (d - 1), ‖v ⟨i.1 + 1, by omega⟩‖ ^ 2 := rfl
  rw [h1]
  have hd_eq : d = (d - 1) + 1 := by omega
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr hd_eq
  have hsum_eq : (∑ j : Fin d, ‖v j‖ ^ 2) = ∑ j : Fin ((d - 1) + 1), ‖v (e.symm j)‖ ^ 2 :=
    (Equiv.sum_comp e.symm (fun j => ‖v j‖ ^ 2)).symm
  rw [hsum_eq, Fin.sum_univ_succ]
  have hmatch : ∀ i : Fin (d - 1), e.symm i.succ = (⟨i.1 + 1, by omega⟩ : Fin d) := by
    intro i; ext; simp [e]
  simp_rw [hmatch]
  linarith [sq_nonneg ‖v (e.symm 0)‖]

noncomputable def uClm (d : ℕ) (hd : 3 ≤ d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • EuclideanSpace.proj ⟨1, by omega⟩ -
    (1 / 50 : ℝ) • EuclideanSpace.proj ⟨0, by omega⟩

noncomputable def θy (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  Real.pi / 2 - Real.arcsin (y ⟨1, by omega⟩)

noncomputable def φy (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  Real.arctan (y ⟨0, by omega⟩ / Real.sqrt (1 - (y ⟨0, by omega⟩) ^ 2 - (y ⟨1, by omega⟩) ^ 2))

noncomputable def flocY (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  AFun (θy d hd y) + (1 / 2 : ℝ) * φy d hd y

noncomputable def uY (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  (1 / 2 : ℝ) * y ⟨0, by omega⟩ - (1 / 50 : ℝ) * Real.sqrt (1 - ‖y‖ ^ 2)

noncomputable def ftildeY (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  flocY d hd y - uY d hd y - 1 / 50

lemma cos_div_two_sin_half_bounds :
    (85 / 100 : ℝ) < Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ)) ∧
      Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ)) < (93 / 100 : ℝ) := by
  have hsin_lt : Real.sin (1 / 2 : ℝ) < 1 / 2 := Real.sin_lt (by norm_num)
  have hsin_gt : 1 / 2 - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)
  have hsin4_lt : Real.sin (1 / 4 : ℝ) < 1 / 4 := Real.sin_lt (by norm_num)
  have hsin4_gt : 1 / 4 - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4 : ℝ) :=
    Real.sin_gt_sub_cube (x := 1 / 4) (by norm_num)
  have hsin4_pos : 0 < Real.sin (1 / 4 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos_eq : Real.cos (1 / 2 : ℝ) = 1 - 2 * Real.sin (1 / 4 : ℝ) ^ 2 := by
    have := Real.cos_two_mul (1 / 4 : ℝ)
    have h2 : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [h2] at this
    linarith [Real.sin_sq_add_cos_sq (1 / 4 : ℝ)]
  have hcos_gt : (7 / 8 : ℝ) < Real.cos (1 / 2 : ℝ) := by
    rw [hcos_eq]
    nlinarith [sq_nonneg (Real.sin (1 / 4 : ℝ)), hsin4_lt, hsin4_pos]
  have hcos_lt : Real.cos (1 / 2 : ℝ) < (88 / 100 : ℝ) := by
    rw [hcos_eq]
    nlinarith [sq_nonneg (Real.sin (1 / 4 : ℝ)), hsin4_gt]
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) := sin_half_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

lemma ftildeY_zero (d : ℕ) (hd : 3 ≤ d) : ftildeY d hd 0 = 0 := by
  simp [ftildeY, flocY, θy, φy, uY, AFun_p0]

lemma ftildeY_contDiffAt_zero (d : ℕ) (hd : 3 ≤ d) :
    ∃ r₀ > 0, ContDiffOn ℝ (⊤ : ℕ∞) (ftildeY d hd) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀) ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀,
        θy d hd y ∈ Metric.ball (Real.pi / 2) (Classical.choose AFun_eventually_contDiff) ∧
        ‖y‖ < 1 / 4 := by
  have hspec := Classical.choose_spec AFun_eventually_contDiff
  let ρ' := Classical.choose AFun_eventually_contDiff
  have hρ' : 0 < ρ' := hspec.1
  have hA_cd' : ContDiffOn ℝ (⊤ : ℕ∞) AFun (Metric.ball (Real.pi / 2) ρ') := hspec.2.1
  have hθ_cont : ContinuousAt (θy d hd) 0 := by
    unfold θy
    refine continuousAt_const.sub (Real.continuous_arcsin.continuousAt.comp ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨1, by omega⟩).continuous.continuousAt
  have hθ_ball : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin (d - 1))), θy d hd y ∈ Metric.ball (Real.pi / 2) ρ' :=
    hθ_cont.eventually (Metric.isOpen_ball.mem_nhds (by simp [θy, hρ']))
  obtain ⟨r1, hr1, hball1⟩ := Metric.eventually_nhds_iff.mp hθ_ball
  let r₀ := min r1 (1 / 4 : ℝ)
  have hr₀ : 0 < r₀ := lt_min hr1 (by norm_num)
  refine ⟨r₀, hr₀, ?_, fun y hy => ?_⟩
  · intro y hy
    have hy_norm : ‖y‖ < 1 / 4 := lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_right _ _)
    have hy1_abs : |y ⟨1, by omega⟩| < 1 / 4 :=
      lt_of_le_of_lt (PiLp.norm_apply_le y ⟨1, by omega⟩) hy_norm
    have hy0_abs : |y ⟨0, by omega⟩| < 1 / 4 :=
      lt_of_le_of_lt (PiLp.norm_apply_le y ⟨0, by omega⟩) hy_norm
    have hθ_in : θy d hd y ∈ Metric.ball (Real.pi / 2) ρ' := by
      apply hball1
      rw [dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_left _ _)
    have hproj0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (d - 1)) => z ⟨0, by omega⟩) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨0, by omega⟩).contDiff.contDiffAt
    have hproj1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (d - 1)) => z ⟨1, by omega⟩) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨1, by omega⟩).contDiff.contDiffAt
    have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (θy d hd) y := by
      unfold θy
      have harcsin : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin (y ⟨1, by omega⟩) :=
        Real.contDiffAt_arcsin (by linarith [abs_lt.mp hy1_abs]) (by linarith [abs_lt.mp hy1_abs])
      exact contDiffAt_const.sub (ContDiffAt.comp (g := Real.arcsin) y harcsin hproj1)
    have hAθ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => AFun (θy d hd z)) y :=
      (hA_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hθ_in)).comp y hθ_cd
    have hrad_pos : 0 < 1 - (y ⟨0, by omega⟩) ^ 2 - (y ⟨1, by omega⟩) ^ 2 := by
      have h0sq : (y ⟨0, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy0_abs]
      have h1sq : (y ⟨1, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy1_abs]
      linarith
    have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (φy d hd) y := by
      unfold φy
      have hinner : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : EuclideanSpace ℝ (Fin (d - 1)) =>
            1 - (z ⟨0, by omega⟩) ^ 2 - (z ⟨1, by omega⟩) ^ 2) y :=
        (contDiffAt_const.sub (hproj0.pow 2)).sub (hproj1.pow 2)
      have hsq := hinner.sqrt hrad_pos.ne'
      have hdiv := hproj0.div hsq (Real.sqrt_pos.mpr hrad_pos).ne'
      exact Real.contDiff_arctan.contDiffAt.comp y hdiv
    have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (d - 1)) => ‖z‖ ^ 2) y := by
      have heq : (fun z : EuclideanSpace ℝ (Fin (d - 1)) => ‖z‖ ^ 2) =
          fun z => ∑ i : Fin (d - 1), (z i) ^ 2 := by
        ext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) i).contDiff.contDiffAt).pow 2
    have hnorm_pos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hu_cd : ContDiffAt ℝ (⊤ : ℕ∞) (uY d hd) y := by
      unfold uY
      exact (contDiffAt_const.mul hproj0).sub
        (contDiffAt_const.mul ((contDiffAt_const.sub hnorm_cd).sqrt hnorm_pos.ne'))
    have hft_cd : ContDiffAt ℝ (⊤ : ℕ∞) (ftildeY d hd) y :=
      ((hAθ_cd.add (contDiffAt_const.mul hφ_cd)).sub hu_cd).sub contDiffAt_const
    exact hft_cd.contDiffWithinAt
  · refine ⟨hball1 ?_, ?_⟩
    · rw [dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_left _ _)
    · exact lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_right _ _)

lemma iteratedFDeriv_two_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {y₀ : E} (hG : ContDiffAt ℝ (2 : ℕ) G y₀) (w : E) :
    HasDerivAt (deriv (fun t : ℝ => G (y₀ + t • w))) ((iteratedFDeriv ℝ 2 G y₀) ![w, w]) 0 := by
  have h1 : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ G) y₀ := hG.fderiv_right (m := (1 : ℕ)) le_rfl
  have hfd2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y₀) y₀ :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
  rw [show y₀ = y₀ + (0 : ℝ) • w by simp] at hfd2
  have hcomp := hfd2.comp_hasDerivAt 0 hline
  have happ := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 hcomp)
  have hev : ∀ᶠ t in nhds (0 : ℝ), deriv (fun s : ℝ => G (y₀ + s • w)) t = fderiv ℝ G (y₀ + t • w) w := by
    obtain ⟨u, hu, hcd⟩ := hG.contDiffOn (m := (1 : ℕ)) (by norm_num) (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
    let r' : ℝ := r / (‖w‖ + 1)
    have hr' : 0 < r' := div_pos hr (by positivity)
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨r', hr', fun t ht => ?_⟩
    have ht_lt : |t| < r' := by simpa [Real.dist_eq] using ht
    have hmem_ball : y₀ + t • w ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hmul : |t| * ‖w‖ ≤ r' * ‖w‖ := mul_le_mul_of_nonneg_right ht_lt.le (norm_nonneg w)
      have hrw : r' * ‖w‖ < r := by
        dsimp [r']
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hdiff : DifferentiableAt ℝ G (y₀ + t • w) :=
      (hcd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball) hball)).differentiableAt
        (by simp)
    have hl : HasDerivAt (fun s : ℝ => y₀ + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y₀
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hl).deriv
  have happ' := happ.congr_of_eventuallyEq hev
  refine happ'.congr_deriv ?_
  simp [iteratedFDeriv_two_apply]

lemma contDiffAt_deriv_of_contDiffAt {g : ℝ → ℝ} {t₀ : ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ (n + 1 : ℕ) g t₀) : ContDiffAt ℝ n (deriv g) t₀ := by
  obtain ⟨u, hu, hcd⟩ := hg.contDiffOn (m := (1 : ℕ)) (by norm_cast; omega) (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
  have hev : ∀ᶠ t in nhds t₀, deriv g t = fderiv ℝ g t 1 := by
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨r, hr, fun t ht => ?_⟩
    have hd := ((hcd.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
    exact hd.hasFDerivAt.hasDerivAt.deriv
  have h1 : ContDiffAt ℝ n (fun t => fderiv ℝ g t 1) t₀ := by
    have hfd := hg.fderiv_right (m := n) (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t₀ hfd
  exact h1.congr_of_eventuallyEq hev

lemma odd_second_deriv_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ (2 : ℕ) g 0)
    (hodd : ∀ᶠ t in nhds (0 : ℝ), g (-t) = -g t) :
    deriv (deriv g) 0 = 0 := by
  obtain ⟨u, hu, hcd⟩ := hg.contDiffOn (m := (1 : ℕ)) (by norm_num) (by simp)
  have h1 : ContDiffAt ℝ (1 : ℕ) (deriv g) 0 := contDiffAt_deriv_of_contDiffAt hg
  have hdiff : DifferentiableAt ℝ (deriv g) 0 := h1.differentiableAt (by simp)
  have heven : ∀ᶠ t in nhds (0 : ℝ), deriv g (-t) = deriv g t := by
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hu hodd)
    have hcd_b : ContDiffOn ℝ (1 : ℕ) g (Metric.ball (0 : ℝ) r) :=
      hcd.mono fun x hx => (hball hx).1
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨r, hr, fun t ht => ?_⟩
    have hneg_mem : -t ∈ Metric.ball (0 : ℝ) r := by simpa [mem_ball_zero_iff] using ht
    have hd1 : HasDerivAt g (deriv g (-t)) (-t) :=
      ((hcd_b.contDiffAt (Metric.isOpen_ball.mem_nhds hneg_mem)).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => g (-s)) (-deriv g (-t)) t := by
      have hc := hd1.comp t (hasDerivAt_neg t)
      exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd3 : HasDerivAt (fun s : ℝ => -g s) (-deriv g t) t := by
      have hn := (((hcd_b.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).neg
      exact hn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hev_t : ∀ᶠ s in nhds t, -g s = g (-s) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact (hball hs).2.symm
    have heq_d := (hd2.congr_of_eventuallyEq hev_t).unique hd3
    linarith
  have hd_left : HasDerivAt (fun t : ℝ => deriv g (-t)) (-deriv (deriv g) 0) 0 := by
    have hda : HasDerivAt (deriv g) (deriv (deriv g) 0) (- (0 : ℝ)) := by
      simpa [neg_zero] using hdiff.hasDerivAt
    have hc := hda.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hd_right : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hdiff.hasDerivAt
  have heq_d2 := (hd_left.congr_of_eventuallyEq (heven.mono fun _ h => h.symm)).unique hd_right
  linarith

lemma ftildeY_contDiffAt_zero' (d : ℕ) (hd : 3 ≤ d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ftildeY d hd) 0 := by
  obtain ⟨r₀, hr₀, hcd, _⟩ := ftildeY_contDiffAt_zero d hd
  exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))

lemma ftildeY_fderiv_zero (d : ℕ) (hd : 3 ≤ d) :
    fderiv ℝ (ftildeY d hd) 0 = 0 := by
  ext w
  rw [zero_apply]
  set w0 : ℝ := w ⟨0, by omega⟩
  set w1 : ℝ := w ⟨1, by omega⟩
  have hθ0 : θy d hd (0 : EuclideanSpace ℝ (Fin (d - 1))) = Real.pi / 2 := by
    simp [θy]
  have hθ_deriv : HasDerivAt (fun t : ℝ => θy d hd (t • w)) (-w1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * w1) w1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const w1
    have harc : HasDerivAt Real.arcsin 1 (0 * w1) := by
      simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
    have hcomp := (harc.comp (0 : ℝ) h1).const_sub (Real.pi / 2)
    refine (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [θy, w1]
  have hA_deriv : HasDerivAt AFun 0 (θy d hd (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
    rw [hθ0]
    have hspec := Classical.choose_spec AFun_eventually_contDiff
    have hmem : Real.pi / 2 ∈ Metric.ball (Real.pi / 2) (Classical.choose AFun_eventually_contDiff) :=
      Metric.mem_ball_self hspec.1
    simpa [vFun_p0] using (hspec.2.2 _ hmem).1
  have hAθ_deriv : HasDerivAt (fun t : ℝ => AFun (θy d hd (t • w))) 0 0 := by
    have hA' : HasDerivAt AFun 0 (θy d hd ((0 : ℝ) • w)) := by simpa using hA_deriv
    exact ((hA'.comp (0 : ℝ) hθ_deriv).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hden_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (t * w0) ^ 2 - (t * w1) ^ 2)) 0 0 := by
    have h0d : HasDerivAt (fun t : ℝ => (t * w0) ^ 2) 0 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).mul_const w0).pow 2).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have h1d : HasDerivAt (fun t : ℝ => (t * w1) ^ 2) 0 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).mul_const w1).pow 2).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have h1 : HasDerivAt (fun t : ℝ => 1 - (t * w0) ^ 2 - (t * w1) ^ 2) 0 0 := by
      exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h0d).sub h1d).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    simpa using h1.sqrt (by norm_num)
  have hφ_deriv : HasDerivAt (fun t : ℝ => φy d hd (t • w)) w0 0 := by
    have hnum : HasDerivAt (fun t : ℝ => t * w0) w0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const w0
    have hquot : HasDerivAt (fun t : ℝ => (t * w0) / Real.sqrt (1 - (t * w0) ^ 2 - (t * w1) ^ 2)) w0 0 := by
      exact ((hnum.div hden_deriv (by norm_num)).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have harct0 : HasDerivAt Real.arctan (1 / (1 + (0 * w0 / Real.sqrt (1 - (0 * w0) ^ 2 - (0 * w1) ^ 2)) ^ 2))
        (0 * w0 / Real.sqrt (1 - (0 * w0) ^ 2 - (0 * w1) ^ 2)) := by
      simpa using Real.hasDerivAt_arctan (0 : ℝ)
    have harct := harct0.comp (0 : ℝ) hquot
    refine (harct.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [φy, w0, w1]
  have hu_deriv : HasDerivAt (fun t : ℝ => uY d hd (t • w)) ((1 / 2 : ℝ) * w0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t * w0)) ((1 / 2 : ℝ) * w0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w0).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖w‖ ^ 2) 0 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hnorm : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * ‖w‖ ^ 2) 0 0 := by
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hsq : HasDerivAt (fun t : ℝ => (1 / 50 : ℝ) * Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2)) 0 0 := by
      simpa using (hnorm.sqrt (by norm_num)).const_mul (1 / 50 : ℝ)
    have hsub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t * w0) - (1 / 50 : ℝ) * Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2))
        ((1 / 2 : ℝ) * w0) 0 := by
      exact ((h1.sub hsq).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [uY, w0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hft_line : HasDerivAt (fun t : ℝ => ftildeY d hd (t • w)) 0 0 := by
    have hsum : HasDerivAt (fun t : ℝ => AFun (θy d hd (t • w)) + (1 / 2 : ℝ) * φy d hd (t • w) -
        uY d hd (t • w) - 1 / 50) 0 0 := by
      exact ((((hAθ_deriv.add (hφ_deriv.const_mul (1 / 2 : ℝ))).sub hu_deriv).sub
        (hasDerivAt_const (0 : ℝ) (1 / 50 : ℝ))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [ftildeY, flocY]
  have hft_diff : DifferentiableAt ℝ (ftildeY d hd) ((0 : ℝ) • w) := by
    simpa using (ftildeY_contDiffAt_zero' d hd).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hcomp := hft_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  simpa using hcomp.unique hft_line

lemma ftildeY_second_deriv_zero (d : ℕ) (hd : 3 ≤ d) (w : EuclideanSpace ℝ (Fin (d - 1))) :
    (iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w] =
      (-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) * (w ⟨1, by omega⟩) ^ 2 -
        (1 / 50 : ℝ) * ‖w‖ ^ 2 := by
  set w0 : ℝ := w ⟨0, by omega⟩
  set w1 : ℝ := w ⟨1, by omega⟩
  let a : ℝ → ℝ := fun t => AFun (θy d hd (t • w))
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * φy d hd (t • w) - (1 / 2 : ℝ) * (t * w0)
  let b : ℝ → ℝ := fun t => (1 / 50 : ℝ) * Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2) - 1 / 50
  have heq_ft : ∀ t : ℝ, ftildeY d hd (t • w) = a t + g t + b t := by
    intro t
    simp only [a, g, b, ftildeY, flocY, uY, w0]
    have hn : ‖t • w‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [PiLp.smul_apply, smul_eq_mul, hn]
    ring
  obtain ⟨r₀, hr₀, hcd_ft, hball_ft⟩ := ftildeY_contDiffAt_zero d hd
  have hspec := Classical.choose_spec AFun_eventually_contDiff
  have hcont_tw : Filter.Tendsto (fun t : ℝ => t • w) (nhds 0) (nhds 0) := by
    have hca : ContinuousAt (fun t : ℝ => t • w) 0 :=
      (continuousAt_id : ContinuousAt (fun t : ℝ => t) 0).smul continuousAt_const
    simpa using hca.tendsto
  have hev_ball : ∀ᶠ t in nhds (0 : ℝ), t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀ :=
    hcont_tw.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have ha_deriv : HasDerivAt (deriv a)
      ((-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) * w1 ^ 2) 0 := by
    let q : ℝ → ℝ := fun t => -w1 / Real.sqrt (1 - (t * w1) ^ 2)
    have hderiv_a_eq : ∀ᶠ t in nhds (0 : ℝ), deriv a t = vFun (θy d hd (t • w)) * q t := by
      filter_upwards [hev_ball] with t ht
      have hnorm : ‖t • w‖ < 1 / 4 := (hball_ft _ ht).2
      have hw1_lt : |t * w1| < 1 / 4 := by
        have hle := PiLp.norm_apply_le (t • w) ⟨1, by omega⟩
        simpa [w1] using lt_of_le_of_lt hle hnorm
      have hθ_ball : θy d hd (t • w) ∈ Metric.ball (Real.pi / 2) (Classical.choose AFun_eventually_contDiff) :=
        (hball_ft _ ht).1
      have hA_at : HasDerivAt AFun (vFun (θy d hd (t • w))) (θy d hd (t • w)) :=
        (hspec.2.2 _ hθ_ball).1
      have h1 : HasDerivAt (fun s : ℝ => s * w1) w1 t := by
        simpa using (hasDerivAt_id t).mul_const w1
      have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (t * w1) ^ 2)) (t * w1) :=
        Real.hasDerivAt_arcsin (by linarith [abs_lt.mp hw1_lt]) (by linarith [abs_lt.mp hw1_lt])
      have hθ_at : HasDerivAt (fun s : ℝ => θy d hd (s • w)) (q t) t := by
        have hc := (harc.comp t h1).const_sub (Real.pi / 2)
        refine (hc.congr_deriv (by simp [q]; ring)).congr_of_eventuallyEq ?_
        filter_upwards with s; simp [θy, w1]
      exact (hA_at.comp t hθ_at).deriv
    have hθ0_at : HasDerivAt (fun t : ℝ => θy d hd (t • w)) (-w1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s * w1) w1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const w1
      have harc : HasDerivAt Real.arcsin 1 (0 * w1) := by
        simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
      refine ((harc.comp (0 : ℝ) h1).const_sub (Real.pi / 2)).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
      filter_upwards with s; simp [θy, w1]
    have hv_comp : HasDerivAt (fun t : ℝ => vFun (θy d hd (t • w)))
        ((-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) * (-w1)) 0 := by
      have hv0 : HasDerivAt vFun (-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ)))
          (θy d hd ((0 : ℝ) • w)) := by
        simpa [θy] using vFun_hasDerivAt_p0
      exact hv0.comp (0 : ℝ) hθ0_at
    have hq_at : HasDerivAt q 0 0 := by
      have hp : HasDerivAt (fun t : ℝ => (t * w1) ^ 2) 0 0 := by
        exact (((hasDerivAt_id (0 : ℝ)).mul_const w1).pow 2).congr_deriv (by simp)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hlin : HasDerivAt (fun t : ℝ => 1 - (t * w1) ^ 2) 0 0 := by
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hp).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (t * w1) ^ 2)) 0 0 := by
        simpa using hlin.sqrt (by norm_num)
      have hdiv := ((hasDerivAt_const (0 : ℝ) (-w1)).div hsq (by norm_num)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
      exact hdiv.congr_deriv (by simp)
    have hprod := hv_comp.mul hq_at
    have hprod' : HasDerivAt (fun t : ℝ => vFun (θy d hd (t • w)) * q t)
        ((-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) * w1 ^ 2) 0 := by
      refine hprod.congr_deriv ?_
      have hv0_eq : vFun (θy d hd ((0 : ℝ) • w)) = 0 := by simpa [θy] using vFun_p0
      rw [hv0_eq]
      simp [q]; ring
    exact hprod'.congr_of_eventuallyEq hderiv_a_eq
  have hg_deriv : HasDerivAt (deriv g) 0 0 := by
    have htw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t • w) := contDiff_id.smul contDiff_const
    have hφ_cdAt : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => φy d hd (t • w)) 0 := by
      obtain ⟨r1, hr1, hball1⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_ball
      have hφ_on : ContDiffOn ℝ (⊤ : ℕ∞) (φy d hd) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀) := by
        intro y hy
        have hnorm : ‖y‖ < 1 / 4 := (hball_ft y hy).2
        have hy0 : |y ⟨0, by omega⟩| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le y _) hnorm
        have hy1 : |y ⟨1, by omega⟩| < 1 / 4 := lt_of_le_of_lt (PiLp.norm_apply_le y _) hnorm
        have h0sq : (y ⟨0, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy0]
        have h1sq : (y ⟨1, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy1]
        have hrad : 0 < 1 - (y ⟨0, by omega⟩) ^ 2 - (y ⟨1, by omega⟩) ^ 2 := by linarith
        have hp0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (d - 1)) => z ⟨0, by omega⟩) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨0, by omega⟩).contDiff.contDiffAt
        have hp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin (d - 1)) => z ⟨1, by omega⟩) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨1, by omega⟩).contDiff.contDiffAt
        have hin : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun z : EuclideanSpace ℝ (Fin (d - 1)) => 1 - (z ⟨0, by omega⟩) ^ 2 - (z ⟨1, by omega⟩) ^ 2) y :=
          (contDiffAt_const.sub (hp0.pow 2)).sub (hp1.pow 2)
        exact (Real.contDiff_arctan.contDiffAt.comp y (hp0.div (hin.sqrt hrad.ne') (Real.sqrt_pos.mpr hrad).ne')).contDiffWithinAt
      have hcomp := (hφ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hball1 (Metric.mem_ball_self hr1)))).comp 0 htw_cd.contDiffAt
      exact hcomp.of_le (WithTop.coe_le_coe.mpr le_top)
    have hg_cd : ContDiffAt ℝ (2 : ℕ) g 0 :=
      (contDiffAt_const.mul hφ_cdAt).sub (contDiffAt_const.mul (contDiffAt_id.mul contDiffAt_const))
    have hg_odd : ∀ᶠ t in nhds (0 : ℝ), g (-t) = -g t := by
      filter_upwards with t
      simp only [g, φy, w0]
      have hneg_smul : ((-t) • w) ⟨0, by omega⟩ = -(t * w ⟨0, by omega⟩) := by simp
      have hneg_smul1 : ((-t) • w) ⟨1, by omega⟩ = -(t * w ⟨1, by omega⟩) := by simp
      have hpos_smul : (t • w) ⟨0, by omega⟩ = t * w ⟨0, by omega⟩ := by simp
      have hpos_smul1 : (t • w) ⟨1, by omega⟩ = t * w ⟨1, by omega⟩ := by simp
      rw [hneg_smul, hneg_smul1, hpos_smul, hpos_smul1]
      have hsq0 : (-(t * w ⟨0, by omega⟩)) ^ 2 = (t * w ⟨0, by omega⟩) ^ 2 := neg_sq _
      have hsq1 : (-(t * w ⟨1, by omega⟩)) ^ 2 = (t * w ⟨1, by omega⟩) ^ 2 := neg_sq _
      rw [hsq0, hsq1, neg_div, Real.arctan_neg]
      ring
    have hd2_zero : deriv (deriv g) 0 = 0 := odd_second_deriv_zero hg_cd hg_odd
    have h1 : ContDiffAt ℝ (1 : ℕ) (deriv g) 0 := contDiffAt_deriv_of_contDiffAt hg_cd
    simpa [hd2_zero] using (h1.differentiableAt (by simp)).hasDerivAt
  have hb_deriv : HasDerivAt (deriv b) (-(1 / 50 : ℝ) * ‖w‖ ^ 2) 0 := by
    have hev_b : ∀ᶠ t in nhds (0 : ℝ), deriv b t = (-(1 / 50 : ℝ) * ‖w‖ ^ 2) * (t / Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2)) := by
      have hcont : ContinuousAt (fun t : ℝ => 1 - t ^ 2 * ‖w‖ ^ 2) 0 :=
        continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)
      filter_upwards [hcont.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0 ^ 2 * ‖w‖ ^ 2))] with t ht
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 * ‖w‖ ^ 2) (2 * t * ‖w‖ ^ 2) t := by
        exact (((hasDerivAt_id t).pow 2).mul_const (‖w‖ ^ 2)).congr_deriv (by simp [id])
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hlin : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * ‖w‖ ^ 2) (-2 * t * ‖w‖ ^ 2) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hb_t : HasDerivAt b ((1 / 50 : ℝ) * ((-2 * t * ‖w‖ ^ 2) / (2 * Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2)))) t := by
        exact (((hlin.sqrt ht.ne').const_mul (1 / 50 : ℝ)).sub (hasDerivAt_const t (1 / 50 : ℝ))).congr_deriv
          (by ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hb_t.deriv]
      have hsq_pos : 0 < Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2) := Real.sqrt_pos.mpr ht
      field_simp [hsq_pos.ne']
    have hq_at : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2 * ‖w‖ ^ 2)) 1 0 := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 * ‖w‖ ^ 2) 0 0 := by
        exact (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)).congr_deriv (by simp)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hlin : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * ‖w‖ ^ 2) 0 0 := by
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hp).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2 * ‖w‖ ^ 2)) 0 0 := by
        simpa using hlin.sqrt (by norm_num)
      have hdiv := ((hasDerivAt_id (0 : ℝ)).div hsq (by norm_num)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
      exact hdiv.congr_deriv (by simp)
    exact ((hq_at.const_mul (-(1 / 50 : ℝ) * ‖w‖ ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq hev_b
  have hsum_deriv : HasDerivAt (deriv (fun t : ℝ => ftildeY d hd (t • w)))
      ((-Real.cos (1 / 2 : ℝ) / (2 * Real.sin (1 / 2 : ℝ))) * w1 ^ 2 - (1 / 50 : ℝ) * ‖w‖ ^ 2) 0 := by
    have hderiv_eq : ∀ᶠ t in nhds (0 : ℝ),
        deriv (fun s : ℝ => ftildeY d hd (s • w)) t = deriv a t + deriv g t + deriv b t := by
      have hev_bpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 - t ^ 2 * ‖w‖ ^ 2 := by
        have hcont : ContinuousAt (fun t : ℝ => 1 - t ^ 2 * ‖w‖ ^ 2) 0 :=
          continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)
        exact hcont.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hev_ball, hev_bpos] with t ht hbp
      have ha_diff : DifferentiableAt ℝ a t := by
        have hnorm : ‖t • w‖ < 1 / 4 := (hball_ft _ ht).2
        have hw1_lt : |t * w1| < 1 / 4 := by
          simpa [w1] using lt_of_le_of_lt (PiLp.norm_apply_le (t • w) ⟨1, by omega⟩) hnorm
        have hA_at := (hspec.2.2 _ (hball_ft _ ht).1).1
        have h1 : HasDerivAt (fun s : ℝ => s * w1) w1 t := by
          simpa using (hasDerivAt_id t).mul_const w1
        have harc := Real.hasDerivAt_arcsin (x := t * w1)
          (by linarith [abs_lt.mp hw1_lt]) (by linarith [abs_lt.mp hw1_lt])
        have hθ_at : HasDerivAt (fun s : ℝ => θy d hd (s • w)) (-w1 / Real.sqrt (1 - (t * w1) ^ 2)) t := by
          refine ((harc.comp t h1).const_sub (Real.pi / 2)).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
          filter_upwards with s; simp [θy, w1]
        exact (hA_at.comp t hθ_at).differentiableAt
      have hb_diff : DifferentiableAt ℝ b t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2 * ‖w‖ ^ 2) (2 * t * ‖w‖ ^ 2) t := by
          exact (((hasDerivAt_id t).pow 2).mul_const (‖w‖ ^ 2)).congr_deriv (by simp [id])
            |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        have hlin : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * ‖w‖ ^ 2) (-2 * t * ‖w‖ ^ 2) t := by
          exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
            |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        exact (((hlin.sqrt hbp.ne').const_mul (1 / 50 : ℝ)).sub (hasDerivAt_const t (1 / 50 : ℝ))).differentiableAt
      have hg_diff : DifferentiableAt ℝ g t := by
        have hnorm : ‖t • w‖ < 1 / 4 := (hball_ft _ ht).2
        have hy0 : |t * w0| < 1 / 4 := by
          simpa [w0] using lt_of_le_of_lt (PiLp.norm_apply_le (t • w) ⟨0, by omega⟩) hnorm
        have hy1 : |t * w1| < 1 / 4 := by
          simpa [w1] using lt_of_le_of_lt (PiLp.norm_apply_le (t • w) ⟨1, by omega⟩) hnorm
        have hrad : 0 < 1 - (t * w0) ^ 2 - (t * w1) ^ 2 := by
          have h0 : (t * w0) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy0]
          have h1 : (t * w1) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hy1]
          linarith
        have h0d : HasDerivAt (fun s : ℝ => s * w0) w0 t := by
          simpa using (hasDerivAt_id t).mul_const w0
        have h1d : HasDerivAt (fun s : ℝ => s * w1) w1 t := by
          simpa using (hasDerivAt_id t).mul_const w1
        have hrad_d : DifferentiableAt ℝ (fun s : ℝ => 1 - (s * w0) ^ 2 - (s * w1) ^ 2) t :=
          ((differentiableAt_const _).sub (h0d.differentiableAt.pow 2)).sub (h1d.differentiableAt.pow 2)
        have hφ_d : DifferentiableAt ℝ (fun s : ℝ => φy d hd (s • w)) t := by
          have hd' : DifferentiableAt ℝ (fun s => Real.arctan ((s * w0) / Real.sqrt (1 - (s * w0) ^ 2 - (s * w1) ^ 2))) t :=
            (Real.differentiableAt_arctan _).comp t (h0d.differentiableAt.div (hrad_d.sqrt hrad.ne') (Real.sqrt_pos.mpr hrad).ne')
          simpa [φy, w0, w1] using hd'
        exact ((differentiableAt_const _).mul hφ_d).sub ((differentiableAt_const _).mul h0d.differentiableAt)
      have heq_fn : (fun s : ℝ => ftildeY d hd (s • w)) = a + g + b := funext heq_ft
      rw [heq_fn, deriv_add (ha_diff.add hg_diff) hb_diff, deriv_add ha_diff hg_diff]
    have hadd := (ha_deriv.add hg_deriv).add hb_deriv
    refine (hadd.congr_deriv (by ring)).congr_of_eventuallyEq hderiv_eq
  have hline2 := iteratedFDeriv_two_line ((ftildeY_contDiffAt_zero' d hd).of_le (WithTop.coe_le_coe.mpr le_top)) w
  have hline2' : HasDerivAt (deriv (fun t : ℝ => ftildeY d hd (t • w))) ((iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w]) 0 := by
    simpa using hline2
  exact hline2'.unique hsum_deriv

lemma ftildeY_second_deriv_bounds_zero (d : ℕ) (hd : 3 ≤ d) (w : EuclideanSpace ℝ (Fin (d - 1))) :
    -(95 / 100 : ℝ) * ‖w‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w] ∧
      (iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w] ≤ -(2 / 100 : ℝ) * ‖w‖ ^ 2 := by
  rw [ftildeY_second_deriv_zero d hd w]
  obtain ⟨hc_gt, hc_lt⟩ := cos_div_two_sin_half_bounds
  have hnorm_w1 : |w ⟨1, by omega⟩| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨1, by omega⟩
  have hw1_le : (w ⟨1, by omega⟩) ^ 2 ≤ ‖w‖ ^ 2 := by
    nlinarith [sq_abs (w ⟨1, by omega⟩), abs_nonneg (w ⟨1, by omega⟩), norm_nonneg w]
  have hw1_nonneg : 0 ≤ (w ⟨1, by omega⟩) ^ 2 := sq_nonneg _
  constructor
  · rw [neg_div]; nlinarith
  · rw [neg_div]; nlinarith

lemma delta_spec (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 800 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (ftildeY d hd) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ)) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ),
        θy d hd y ∈ Metric.ball (Real.pi / 2) (Classical.choose AFun_eventually_contDiff) ∧ ‖y‖ < 1 / 4) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ),
        ‖fderiv ℝ (ftildeY d hd) y‖ < 1 / 1000) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ),
        ∀ j k : Fin (d - 1),
          |fderiv ℝ (fderiv ℝ (ftildeY d hd)) y (EuclideanSpace.single j (1 : ℝ))
              (EuclideanSpace.single k (1 : ℝ)) -
            fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0 (EuclideanSpace.single j (1 : ℝ))
              (EuclideanSpace.single k (1 : ℝ))| < 1 / (100 * (d : ℝ) ^ 2)) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ),
        |vFun (θy d hd y)| < 1 / 10) := by
  obtain ⟨r₀, hr₀, hcd, hball⟩ := ftildeY_contDiffAt_zero d hd
  have hcd0 : ContDiffAt ℝ (⊤ : ℕ∞) (ftildeY d hd) 0 := ftildeY_contDiffAt_zero' d hd
  have h1_cont : ContinuousAt (fderiv ℝ (ftildeY d hd)) 0 :=
    (hcd0.fderiv_right (m := (0 : ℕ)) (by simp)).continuousAt
  have h2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (ftildeY d hd))) 0 :=
    ((hcd0.fderiv_right (m := (1 : ℕ)) (WithTop.coe_le_coe.mpr le_top)).fderiv_right
      (m := (0 : ℕ)) le_rfl).continuousAt
  have hfd_nhds : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin (d - 1))),
      ‖fderiv ℝ (ftildeY d hd) y‖ < 1 / 1000 := by
    have h1_t := h1_cont.tendsto
    rw [ftildeY_fderiv_zero d hd] at h1_t
    have hball1 : Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ) (1 / 1000) ∈
        nhds (0 : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    filter_upwards [h1_t.eventually hball1] with y hy
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hfd2_nhds : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin (d - 1))),
      ∀ j k : Fin (d - 1),
        |fderiv ℝ (fderiv ℝ (ftildeY d hd)) y (EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single k (1 : ℝ)) -
          fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0 (EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single k (1 : ℝ))| < 1 / (100 * (d : ℝ) ^ 2) := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro k
    have hjk_cont : ContinuousAt
        (fun y => fderiv ℝ (fderiv ℝ (ftildeY d hd)) y
          (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ)
          (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt).comp h2_cont)
    have hball_jk : Metric.ball
        (fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0 (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ))) (1 / (100 * (d : ℝ) ^ 2)) ∈
        nhds (fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0 (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ))) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    filter_upwards [hjk_cont.eventually hball_jk] with y hy
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  have hv_nhds : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin (d - 1))), |vFun (θy d hd y)| < 1 / 10 := by
    have hv_cont : ContinuousAt (fun z => vFun (θy d hd z)) 0 := by
      have hθ_c : ContinuousAt (θy d hd) 0 := by
        unfold θy
        refine continuousAt_const.sub (Real.continuous_arcsin.continuousAt.comp ?_)
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d - 1)) ⟨1, by omega⟩).continuous.continuousAt
      have hv_at : ContinuousAt vFun (θy d hd 0) := by
        simpa [θy] using vFun_hasDerivAt_p0.continuousAt
      exact hv_at.comp hθ_c
    have hv_t := hv_cont.tendsto
    have h0 : vFun (θy d hd 0) = 0 := by simpa [θy] using vFun_p0
    rw [h0] at hv_t
    have hv_ball : Metric.ball (0 : ℝ) (1 / 10) ∈ nhds (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [hv_t.eventually hv_ball] with y hy
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  have hall := Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    (Filter.inter_mem hfd_nhds (Filter.inter_mem hfd2_nhds hv_nhds))
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hall
  let δ : ℝ := min (r₁ / 4) (1 / 800)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 800 := min_le_right _ _
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₁ := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    have h3 : 3 * δ < r₁ := by
      have : δ ≤ r₁ / 4 := min_le_left _ _
      linarith
    exact lt_trans hy h3
  have hsub_r0 : Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * δ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀ :=
    fun y hy => (hr₁_ball (hsub hy)).1
  refine ⟨δ, hδ_pos, hδ_le, hcd.mono hsub_r0, fun y hy => hball y (hsub_r0 hy),
    fun y hy => (hr₁_ball (hsub hy)).2.1, fun y hy => (hr₁_ball (hsub hy)).2.2.1,
    fun y hy => (hr₁_ball (hsub hy)).2.2.2⟩

noncomputable def deltaVal (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  Classical.choose (delta_spec d hd)

noncomputable def MVal (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  (2 / 1000 : ℝ) * (deltaVal d hd) ^ 2

noncomputable def tauVal (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  (8 / 10000 : ℝ) * (deltaVal d hd) ^ 2

lemma deltaVal_pos (d : ℕ) (hd : 3 ≤ d) : 0 < deltaVal d hd :=
  (Classical.choose_spec (delta_spec d hd)).1

lemma deltaVal_le (d : ℕ) (hd : 3 ≤ d) : deltaVal d hd ≤ 1 / 800 :=
  (Classical.choose_spec (delta_spec d hd)).2.1

lemma ftildeY_contDiffOn_three_delta (d : ℕ) (hd : 3 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ftildeY d hd) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd)) :=
  (Classical.choose_spec (delta_spec d hd)).2.2.1

lemma ftildeY_fderiv_norm_lt (d : ℕ) (hd : 3 ≤ d)
    {y : EuclideanSpace ℝ (Fin (d - 1))} (hy : y ∈ Metric.ball 0 (3 * deltaVal d hd)) :
    ‖fderiv ℝ (ftildeY d hd) y‖ < 1 / 1000 :=
  (Classical.choose_spec (delta_spec d hd)).2.2.2.2.1 y hy

lemma vFun_theta_abs_lt (d : ℕ) (hd : 3 ≤ d)
    {y : EuclideanSpace ℝ (Fin (d - 1))} (hy : y ∈ Metric.ball 0 (3 * deltaVal d hd)) :
    |vFun (θy d hd y)| < 1 / 10 :=
  (Classical.choose_spec (delta_spec d hd)).2.2.2.2.2.2 y hy

lemma ftildeY_second_deriv_bounds_ball (d : ℕ) (hd : 3 ≤ d)
    {y : EuclideanSpace ℝ (Fin (d - 1))} (hy : y ∈ Metric.ball 0 (3 * deltaVal d hd))
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    -(96 / 100 : ℝ) * ‖w‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] ∧
      (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] ≤ -(1 / 100 : ℝ) * ‖w‖ ^ 2 := by
  have hspec := (Classical.choose_spec (delta_spec d hd)).2.2.2.2.2.1 y hy
  have h0 := ftildeY_second_deriv_bounds_zero d hd w
  have hdiff_eq : (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] -
      (iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w] =
      ((fderiv ℝ (fderiv ℝ (ftildeY d hd)) y - fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0) w) w := by
    simp [iteratedFDeriv_two_apply]
  let B : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ (ftildeY d hd)) y - fderiv ℝ (fderiv ℝ (ftildeY d hd)) 0
  have hw_decomp : w = ∑ j : Fin (d - 1), w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    have hsum_i : (∑ j : Fin (d - 1), w j • EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) i =
        ∑ j : Fin (d - 1), w j * (if j = i then (1 : ℝ) else 0) := by
      simp [PiLp.single_apply, Pi.single_apply]
    rw [hsum_i]
    simp
  have hB_eq : B w w = ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
      w j * w k * B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
    conv_lhs => arg 1; arg 2; rw [hw_decomp]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => arg 2; rw [hw_decomp]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hnorm_bd : |(iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] -
      (iteratedFDeriv ℝ 2 (ftildeY d hd) 0) ![w, w]| ≤ (1 / 100 : ℝ) * ‖w‖ ^ 2 := by
    rw [hdiff_eq]
    change |B w w| ≤ (1 / 100 : ℝ) * ‖w‖ ^ 2
    rw [hB_eq]
    have hterm : ∀ j k : Fin (d - 1),
        |w j * w k * B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))| ≤
          ‖w‖ ^ 2 * (1 / (100 * (d : ℝ) ^ 2)) := fun j k => by
      have hj : |w j| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
      have hk : |w k| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k
      have hBjk : |B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))| ≤
          1 / (100 * (d : ℝ) ^ 2) := (hspec j k).le
      rw [abs_mul, abs_mul]
      have hw_prod : |w j| * |w k| ≤ ‖w‖ ^ 2 := by
        nlinarith [abs_nonneg (w j), abs_nonneg (w k), norm_nonneg w]
      exact mul_le_mul hw_prod hBjk (abs_nonneg _) (sq_nonneg _)
    calc |∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
            w j * w k * B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))|
        ≤ ∑ j : Fin (d - 1), |∑ k : Fin (d - 1),
            w j * w k * B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
            |w j * w k * B (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (d - 1), ∑ _ : Fin (d - 1), (‖w‖ ^ 2 * (1 / (100 * (d : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
      _ = ((d - 1 : ℕ) : ℝ) ^ 2 * (‖w‖ ^ 2 * (1 / (100 * (d : ℝ) ^ 2))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 100 : ℝ) * ‖w‖ ^ 2 := by
          have hd_pos : (0 : ℝ) < d := by positivity
          have hd_le : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          have hsq_le : ((d - 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
          have h1 : ((d - 1 : ℕ) : ℝ) ^ 2 / (100 * (d : ℝ) ^ 2) ≤ 1 / 100 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc ((d - 1 : ℕ) : ℝ) ^ 2 * (‖w‖ ^ 2 * (1 / (100 * (d : ℝ) ^ 2)))
              = (((d - 1 : ℕ) : ℝ) ^ 2 / (100 * (d : ℝ) ^ 2)) * ‖w‖ ^ 2 := by ring
            _ ≤ (1 / 100 : ℝ) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnorm_bd
  constructor <;> linarith

lemma ftildeY_value_bounds_ball (d : ℕ) (hd : 3 ≤ d)
    {y : EuclideanSpace ℝ (Fin (d - 1))} (hy : y ∈ Metric.ball 0 (3 * deltaVal d hd)) :
    -(48 / 100 : ℝ) * ‖y‖ ^ 2 ≤ ftildeY d hd y ∧ ftildeY d hd y ≤ -(1 / 200 : ℝ) * ‖y‖ ^ 2 := by
  let q : ℝ → ℝ := fun t => ftildeY d hd (t • y)
  have hcd_q : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (2 : ℕ) q t := by
    intro t ht
    have hmem : t • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      nlinarith [norm_nonneg y]
    have hft := (ftildeY_contDiffOn_three_delta d hd).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
    have hline : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => s • y) t :=
      (contDiff_id.smul contDiff_const).contDiffAt
    exact (hft.comp t hline).of_le (WithTop.coe_le_coe.mpr le_top)
  have hq_d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt q (fderiv ℝ (ftildeY d hd) (t • y) y) t := by
    intro t ht
    have hmem : t • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      nlinarith [norm_nonneg y]
    have hft := ((ftildeY_contDiffOn_three_delta d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    exact hft.hasFDerivAt.comp_hasDerivAt t hl
  have hq_d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (deriv q) ((iteratedFDeriv ℝ 2 (ftildeY d hd) (t • y)) ![y, y]) t := by
    intro t ht
    have hmem : t • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      nlinarith [norm_nonneg y]
    have hft := ((ftildeY_contDiffOn_three_delta d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)).of_le (m := (2 : ℕ)) (WithTop.coe_le_coe.mpr le_top)
    have hline2 := iteratedFDeriv_two_line hft y
    have hline2' : HasDerivAt (fun u : ℝ => deriv (fun v : ℝ => q (t + v)) u)
        ((iteratedFDeriv ℝ 2 (ftildeY d hd) (t • y)) ![y, y]) 0 := by
      convert hline2 using 1
      ext u
      congr 1
      ext v
      simp [q, add_smul]
    have hderiv_shift : ∀ᶠ u in nhds (0 : ℝ),
        deriv q (t + u) = deriv (fun v : ℝ => q (t + v)) u := by
      filter_upwards with u
      simpa [add_comm] using (deriv_comp_const_add q t u).symm
    have h0 := hline2'.congr_of_eventuallyEq hderiv_shift
    let f₀ : ℝ → ℝ := fun x => deriv q (t + x)
    let g₀ : ℝ → ℝ := fun s => s - t
    have h0' : HasDerivAt f₀ ((iteratedFDeriv ℝ 2 (ftildeY d hd) (t • y)) ![y, y]) (g₀ t) := by
      simpa [f₀, g₀] using h0
    have hsub' : HasDerivAt g₀ 1 t := by
      simpa [g₀] using (hasDerivAt_id t).sub_const t
    have hcomp := h0'.comp t hsub'
    refine (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards with s
    simp [f₀, g₀]
  have hdq_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(96 / 100 : ℝ) * ‖y‖ ^ 2 * t ≤ deriv q t ∧ deriv q t ≤ -(1 / 100 : ℝ) * ‖y‖ ^ 2 * t := by
    intro t ht
    have hmem_t : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        s • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      nlinarith [norm_nonneg y]
    let f1 : ℝ → ℝ := fun s => deriv q s + (96 / 100 : ℝ) * ‖y‖ ^ 2 * s
    let f2 : ℝ → ℝ := fun s => deriv q s + (1 / 100 : ℝ) * ‖y‖ ^ 2 * s
    have hf1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt f1 ((iteratedFDeriv ℝ 2 (ftildeY d hd) (s • y)) ![y, y] + (96 / 100 : ℝ) * ‖y‖ ^ 2) s := by
      intro s hs
      have hlin : HasDerivAt (fun u : ℝ => (96 / 100 : ℝ) * ‖y‖ ^ 2 * u) ((96 / 100 : ℝ) * ‖y‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((96 / 100 : ℝ) * ‖y‖ ^ 2)
      exact ((hq_d2 s hs).add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hf2_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt f2 ((iteratedFDeriv ℝ 2 (ftildeY d hd) (s • y)) ![y, y] + (1 / 100 : ℝ) * ‖y‖ ^ 2) s := by
      intro s hs
      have hlin : HasDerivAt (fun u : ℝ => (1 / 100 : ℝ) * ‖y‖ ^ 2 * u) ((1 / 100 : ℝ) * ‖y‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((1 / 100 : ℝ) * ‖y‖ ^ 2)
      exact ((hq_d2 s hs).add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hf1_mono : MonotoneOn f1 (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun s hs => (hf1_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hf1_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hf1_deriv s (interior_subset hs)).deriv]
        have hbd := (ftildeY_second_deriv_bounds_ball d hd (hmem_t s (interior_subset hs)) y).1
        linarith
    have hf2_anti : AntitoneOn f2 (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact fun s hs => (hf2_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hf2_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hf2_deriv s (interior_subset hs)).deriv]
        have hbd := (ftildeY_second_deriv_bounds_ball d hd (hmem_t s (interior_subset hs)) y).2
        linarith
    have hd0 : deriv q 0 = 0 := by
      rw [(hq_d1 0 (by simp)).deriv]
      simp [ftildeY_fderiv_zero d hd]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    have h1_le := hf1_mono h0_mem ht ht.1
    have h2_le := hf2_anti h0_mem ht ht.1
    simp only [f1, f2, hd0, mul_zero, add_zero] at h1_le h2_le
    exact ⟨by linarith, by linarith⟩
  let g1 : ℝ → ℝ := fun s => q s + (48 / 100 : ℝ) * ‖y‖ ^ 2 * s ^ 2
  let g2 : ℝ → ℝ := fun s => q s + (1 / 200 : ℝ) * ‖y‖ ^ 2 * s ^ 2
  have hg1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g1 (deriv q s + (96 / 100 : ℝ) * ‖y‖ ^ 2 * s) s := by
    intro s hs
    have hsq : HasDerivAt (fun u : ℝ => (48 / 100 : ℝ) * ‖y‖ ^ 2 * u ^ 2) ((96 / 100 : ℝ) * ‖y‖ ^ 2 * s) s := by
      have hp := ((hasDerivAt_id s).pow 2).const_mul ((48 / 100 : ℝ) * ‖y‖ ^ 2)
      exact (hp.congr_deriv (by simp [id]; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hq_s := (hq_d1 s hs).congr_deriv (hq_d1 s hs).deriv.symm
    exact (hq_s.add hsq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hg2_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g2 (deriv q s + (1 / 100 : ℝ) * ‖y‖ ^ 2 * s) s := by
    intro s hs
    have hsq : HasDerivAt (fun u : ℝ => (1 / 200 : ℝ) * ‖y‖ ^ 2 * u ^ 2) ((1 / 100 : ℝ) * ‖y‖ ^ 2 * s) s := by
      have hp := ((hasDerivAt_id s).pow 2).const_mul ((1 / 200 : ℝ) * ‖y‖ ^ 2)
      exact (hp.congr_deriv (by simp [id]; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hq_s := (hq_d1 s hs).congr_deriv (hq_d1 s hs).deriv.symm
    exact (hq_s.add hsq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s hs => (hg1_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg1_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg1_deriv s (interior_subset hs)).deriv]
      linarith [(hdq_bounds s (interior_subset hs)).1]
  have hg2_anti : AntitoneOn g2 (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun s hs => (hg2_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg2_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg2_deriv s (interior_subset hs)).deriv]
      linarith [(hdq_bounds s (interior_subset hs)).2]
  have hq0 : q 0 = 0 := by simp [q, ftildeY_zero d hd]
  have hq1 : q 1 = ftildeY d hd y := by simp [q]
  have hg1_le := hg1_mono (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
  have hg2_le := hg2_anti (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [g1, g2, hq0, hq1, one_pow, mul_one] at hg1_le hg2_le
  exact ⟨by linarith, by linarith⟩

noncomputable def Phi1 (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  ftildeY d hd y + (49 / 100 : ℝ) * ‖y‖ ^ 2

noncomputable def Phi2 (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  (49 / 100 : ℝ) * ‖y‖ ^ 2 - MVal d hd

noncomputable def mFun (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  (Phi1 d hd y + Phi2 d hd y) / 2 + (1 / 2 : ℝ) * smoothAbs (tauVal d hd) (Phi1 d hd y - Phi2 d hd y)

noncomputable def hGlobal (d : ℕ) (hd : 3 ≤ d) (y : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  if ‖y‖ < 2 * deltaVal d hd then mFun d hd y - (49 / 100 : ℝ) * ‖y‖ ^ 2 + MVal d hd else 0

noncomputable def fGlobal (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uClm d hd x + Real.smoothTransition (4 * x ⟨0, by omega⟩ - 1) * hGlobal d hd (projF d hd x)

lemma hGlobal_formula_ball (d : ℕ) (hd : 3 ≤ d) {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : ‖y‖ < 2 * deltaVal d hd) :
    hGlobal d hd y = (1 / 2 : ℝ) * ftildeY d hd y +
      (1 / 2 : ℝ) * smoothAbs (tauVal d hd) (ftildeY d hd y + MVal d hd) + (1 / 2 : ℝ) * MVal d hd := by
  simp only [hGlobal, if_pos hy, mFun, Phi1, Phi2]
  ring

lemma hGlobal_eq_zero_of_gt (d : ℕ) (hd : 3 ≤ d) {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : deltaVal d hd < ‖y‖) :
    hGlobal d hd y = 0 := by
  by_cases hlt : ‖y‖ < 2 * deltaVal d hd
  · have hmem : y ∈ Metric.ball 0 (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [deltaVal_pos d hd]
    have hval := (ftildeY_value_bounds_ball d hd hmem).2
    have hδ := deltaVal_pos d hd
    have hdiff_le : ftildeY d hd y + MVal d hd ≤ -tauVal d hd := by
      have hsq : deltaVal d hd ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      dsimp [MVal, tauVal]
      nlinarith
    rw [hGlobal_formula_ball d hd hlt, smoothAbs_eq_neg (by dsimp [tauVal]; positivity) hdiff_le]
    ring
  · simp [hGlobal, hlt]

lemma hGlobal_eq_ftildeY_add_M_of_le (d : ℕ) (hd : 3 ≤ d) {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : ‖y‖ ≤ deltaVal d hd / 30) :
    hGlobal d hd y = ftildeY d hd y + MVal d hd := by
  have hδ := deltaVal_pos d hd
  have hlt2 : ‖y‖ < 2 * deltaVal d hd := by linarith
  have hmem : y ∈ Metric.ball 0 (3 * deltaVal d hd) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hval := (ftildeY_value_bounds_ball d hd hmem).1
  have hdiff_ge : tauVal d hd ≤ ftildeY d hd y + MVal d hd := by
    have hsq : ‖y‖ ^ 2 ≤ (deltaVal d hd / 30) ^ 2 := by
      nlinarith [norm_nonneg y]
    dsimp [MVal, tauVal]
    nlinarith
  rw [hGlobal_formula_ball d hd hlt2, smoothAbs_eq_pos (by dsimp [tauVal]; positivity) hdiff_ge]
  ring

lemma hGlobal_contDiff (d : ℕ) (hd : 3 ≤ d) :
    ContDiff ℝ (⊤ : ℕ∞) (hGlobal d hd) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hδ := deltaVal_pos d hd
  by_cases hy : ‖y‖ < 2 * deltaVal d hd
  · have hmem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hft : ContDiffAt ℝ (⊤ : ℕ∞) (ftildeY d hd) y :=
      (ftildeY_contDiffOn_three_delta d hd).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => smoothAbs (tauVal d hd) (ftildeY d hd z + MVal d hd)) y :=
      (smoothAbs_contDiff (tauVal d hd)).contDiffAt.comp y (hft.add contDiffAt_const)
    have hg_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z => (1 / 2 : ℝ) * ftildeY d hd z +
          (1 / 2 : ℝ) * smoothAbs (tauVal d hd) (ftildeY d hd z + MVal d hd) + (1 / 2 : ℝ) * MVal d hd) y :=
      ((contDiffAt_const.mul hft).add (contDiffAt_const.mul hsm)).add contDiffAt_const
    refine hg_at.congr_of_eventuallyEq ?_
    have hball_nhds : ∀ᶠ z in nhds y, ‖z‖ < 2 * deltaVal d hd :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds hy)
    filter_upwards [hball_nhds] with z hz
    exact hGlobal_formula_ball d hd hz
  · have hy_gt : deltaVal d hd < ‖y‖ := by linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hy_gt)] with z hz
    exact hGlobal_eq_zero_of_gt d hd hz

lemma fGlobal_contDiff (d : ℕ) (hd : 3 ≤ d) :
    ContDiff ℝ (⊤ : ℕ∞) (fGlobal d hd) := by
  unfold fGlobal
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, by omega⟩).contDiff
  have htr : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.smoothTransition (4 * x ⟨0, by omega⟩ - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hx0).sub contDiff_const)
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => hGlobal d hd (projF d hd x)) :=
    (hGlobal_contDiff d hd).comp (projF d hd).contDiff
  exact (uClm d hd).contDiff.add (htr.mul hh)

lemma hGlobal_fderiv_norm_lt (d : ℕ) (hd : 3 ≤ d) {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : ‖y‖ < 2 * deltaVal d hd) :
    ‖fderiv ℝ (hGlobal d hd) y‖ < 1 / 1000 := by
  have hmem3 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [deltaVal_pos d hd]
  let h0 : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun z =>
    (1 / 2 : ℝ) * ftildeY d hd z +
      (1 / 2 : ℝ) * smoothAbs (tauVal d hd) (ftildeY d hd z + MVal d hd) + (1 / 2 : ℝ) * MVal d hd
  have hev : ∀ᶠ z in nhds y, hGlobal d hd z = h0 z := by
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds hy)] with z hz
    exact hGlobal_formula_ball d hd hz
  have hft_diff : DifferentiableAt ℝ (ftildeY d hd) y :=
    ((ftildeY_contDiffOn_three_delta d hd).contDiffAt (Metric.isOpen_ball.mem_nhds hmem3)).differentiableAt (by simp)
  have hsm_at : HasDerivAt (smoothAbs (tauVal d hd))
      (smoothAbsDeriv (tauVal d hd) (ftildeY d hd y + MVal d hd)) (ftildeY d hd y + MVal d hd) :=
    smoothAbs_hasDerivAt (tauVal d hd) (ftildeY d hd y + MVal d hd)
  have hinner : HasFDerivAt (fun z => ftildeY d hd z + MVal d hd) (fderiv ℝ (ftildeY d hd) y) y := by
    simpa using hft_diff.hasFDerivAt.add_const (MVal d hd)
  have hsm_f : HasFDerivAt (fun z => smoothAbs (tauVal d hd) (ftildeY d hd z + MVal d hd))
      (smoothAbsDeriv (tauVal d hd) (ftildeY d hd y + MVal d hd) • fderiv ℝ (ftildeY d hd) y) y := by
    have hcomp := hsm_at.hasFDerivAt.comp y hinner
    refine hcomp.congr_fderiv ?_
    ext w
    simp [smul_eq_mul, mul_comm]
  set c : ℝ := (1 / 2 : ℝ) * (1 + smoothAbsDeriv (tauVal d hd) (ftildeY d hd y + MVal d hd))
  have hh0 : HasFDerivAt h0 (c • fderiv ℝ (ftildeY d hd) y) y := by
    have h1 := ((hft_diff.hasFDerivAt.const_mul (1 / 2 : ℝ)).add (hsm_f.const_mul (1 / 2 : ℝ))).add_const
      ((1 / 2 : ℝ) * MVal d hd)
    refine h1.congr_fderiv ?_
    ext w
    simp [c]
    ring
  have hfd_eq : fderiv ℝ (hGlobal d hd) y = c • fderiv ℝ (ftildeY d hd) y := by
    rw [Filter.EventuallyEq.fderiv_eq hev, hh0.fderiv]
  rw [hfd_eq, norm_smul, Real.norm_eq_abs]
  have habs_le : |smoothAbsDeriv (tauVal d hd) (ftildeY d hd y + MVal d hd)| ≤ 1 :=
    smoothAbsDeriv_abs_le_one _ _
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith [abs_le.mp habs_le]
  have hc_le : c ≤ 1 := by dsimp [c]; linarith [abs_le.mp habs_le]
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨by linarith, hc_le⟩
  calc |c| * ‖fderiv ℝ (ftildeY d hd) y‖
      ≤ 1 * ‖fderiv ℝ (ftildeY d hd) y‖ := mul_le_mul_of_nonneg_right hc_abs (norm_nonneg _)
    _ < 1 / 1000 := by rw [one_mul]; exact ftildeY_fderiv_norm_lt d hd hmem3

lemma hGlobal_second_deriv_lower (d : ℕ) (hd : 3 ≤ d) {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : ‖y‖ < 2 * deltaVal d hd) (w : EuclideanSpace ℝ (Fin (d - 1))) :
    -(96 / 100 : ℝ) * ‖w‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 (hGlobal d hd) y) ![w, w] := by
  have hmem3 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [deltaVal_pos d hd]
  let u : ℝ → ℝ := fun t => ftildeY d hd (y + t • w) + MVal d hd
  have hu_cdAt : ContDiffAt ℝ (2 : ℕ) u 0 := by
    have hft : ContDiffAt ℝ (⊤ : ℕ∞) (ftildeY d hd) (y + (0 : ℝ) • w) := by
      simpa using (ftildeY_contDiffOn_three_delta d hd).contDiffAt (Metric.isOpen_ball.mem_nhds hmem3)
    have hline : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => y + t • w) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => ftildeY d hd (y + t • w)) 0 :=
      ContDiffAt.comp (g := ftildeY d hd) 0 hft hline
    exact (hcomp.add contDiffAt_const).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_d1 : HasDerivAt u (fderiv ℝ (ftildeY d hd) y w) 0 := by
    have hft : DifferentiableAt ℝ (ftildeY d hd) (y + (0 : ℝ) • w) := by
      simpa using ((ftildeY_contDiffOn_three_delta d hd).contDiffAt
        (Metric.isOpen_ball.mem_nhds hmem3)).differentiableAt (by simp)
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    simpa [u] using (hft.hasFDerivAt.comp_hasDerivAt 0 hl).add_const (MVal d hd)
  have hu_d2 : HasDerivAt (deriv u) ((iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w]) 0 := by
    have hline := iteratedFDeriv_two_line (((ftildeY_contDiffOn_three_delta d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem3)).of_le (WithTop.coe_le_coe.mpr le_top)) w
    have heq_u : deriv u = deriv (fun s => ftildeY d hd (y + s • w)) := by
      ext t
      dsimp [u]
      exact deriv_add_const (MVal d hd)
    rw [heq_u]
    exact hline
  have hev_deriv : ∀ᶠ t in nhds (0 : ℝ),
      deriv (fun s : ℝ => hGlobal d hd (y + s • w)) t =
        ((fun t => (1 / 2 : ℝ) * (1 + smoothAbsDeriv (tauVal d hd) (u t))) * deriv u) t := by
    have hline_c : ContinuousAt (fun t : ℝ => y + t • w) 0 :=
      continuousAt_const.add ((continuousAt_id : ContinuousAt (fun t : ℝ => t) 0).smul continuousAt_const)
    have hcont : Filter.Tendsto (fun t : ℝ => ‖y + t • w‖) (nhds 0) (nhds ‖y‖) := by
      rw [show (fun t : ℝ => ‖y + t • w‖) = (fun a => ‖a‖) ∘ fun t => y + t • w from rfl,
        show ‖y‖ = ‖y + (0 : ℝ) • w‖ by simp]
      exact (continuous_norm.continuousAt.comp hline_c).tendsto
    have hlt_nhds : ∀ᶠ t in nhds (0 : ℝ), ‖y + t • w‖ < 2 * deltaVal d hd :=
      hcont.eventually (Iio_mem_nhds hy)
    have hmem3_nhds : ∀ᶠ t in nhds (0 : ℝ),
        y + t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      filter_upwards [hlt_nhds] with t ht
      rw [Metric.mem_ball, dist_zero_right]; linarith [deltaVal_pos d hd]
    filter_upwards [hlt_nhds, hmem3_nhds] with t ht ht3
    have hft_at : DifferentiableAt ℝ (ftildeY d hd) ((fun s : ℝ => y + s • w) t) :=
      ((ftildeY_contDiffOn_three_delta d hd).contDiffAt
        (Metric.isOpen_ball.mem_nhds ht3)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => y + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    have hft_line : HasDerivAt (fun s : ℝ => ftildeY d hd (y + s • w))
        (fderiv ℝ (ftildeY d hd) (y + t • w) w) t :=
      (hft_at.hasFDerivAt.comp_hasDerivAt t hl).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hu_line : HasDerivAt u (fderiv ℝ (ftildeY d hd) (y + t • w) w) t :=
      hft_line.add_const (MVal d hd)
    have hsm_line := (smoothAbs_hasDerivAt (tauVal d hd) (u t)).comp t hu_line
    have hh0_line := ((hft_line.const_mul (1 / 2 : ℝ)).add (hsm_line.const_mul (1 / 2 : ℝ))).add_const
      ((1 / 2 : ℝ) * MVal d hd)
    have hev_t : ∀ᶠ s in nhds t, hGlobal d hd (y + s • w) =
        (1 / 2 : ℝ) * ftildeY d hd (y + s • w) +
          (1 / 2 : ℝ) * smoothAbs (tauVal d hd) (ftildeY d hd (y + s • w) + MVal d hd) +
          (1 / 2 : ℝ) * MVal d hd := by
      have hct : ContinuousAt (fun s : ℝ => ‖y + s • w‖) t :=
        continuous_norm.continuousAt.comp (continuousAt_const.add
          ((continuousAt_id : ContinuousAt (fun s : ℝ => s) t).smul continuousAt_const))
      filter_upwards [hct.eventually (Iio_mem_nhds ht)] with s hs
      exact hGlobal_formula_ball d hd hs
    have hh_line := hh0_line.congr_of_eventuallyEq hev_t
    rw [Pi.mul_apply, hh_line.deriv, hu_line.deriv]
    ring
  have hc_deriv : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (1 + smoothAbsDeriv (tauVal d hd) (u t)))
      ((1 / 2 : ℝ) * deriv (smoothAbsDeriv (tauVal d hd)) (u 0) * fderiv ℝ (ftildeY d hd) y w) 0 := by
    have hsd := ((smoothAbsDeriv_contDiff (tauVal d hd)).differentiable (by simp) (u 0)).hasDerivAt
    have hcomp := ((hsd.comp 0 hu_d1).const_add 1).const_mul (1 / 2 : ℝ)
    exact hcomp.congr_deriv (by ring)
  have hprod := hc_deriv.mul hu_d2
  have hprod' : HasDerivAt (deriv (fun s : ℝ => hGlobal d hd (y + s • w)))
      (((1 / 2 : ℝ) * deriv (smoothAbsDeriv (tauVal d hd)) (u 0) * fderiv ℝ (ftildeY d hd) y w) *
          deriv u 0 +
        (1 / 2 : ℝ) * (1 + smoothAbsDeriv (tauVal d hd) (u 0)) *
          (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w]) 0 :=
    hprod.congr_of_eventuallyEq hev_deriv
  have hline_h := iteratedFDeriv_two_line
    (((hGlobal_contDiff d hd).contDiffAt (x := y)).of_le (WithTop.coe_le_coe.mpr le_top)) w
  have heq := hline_h.unique hprod'
  rw [heq, hu_d1.deriv]
  have hmono : 0 ≤ deriv (smoothAbsDeriv (tauVal d hd)) (u 0) :=
    (smoothAbsDeriv_monotone (mul_pos (by norm_num) (sq_pos_of_pos (deltaVal_pos d hd)))).deriv_nonneg
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * deriv (smoothAbsDeriv (tauVal d hd)) (u 0) *
      fderiv ℝ (ftildeY d hd) y w * fderiv ℝ (ftildeY d hd) y w := by
    have hsq : 0 ≤ fderiv ℝ (ftildeY d hd) y w * fderiv ℝ (ftildeY d hd) y w := mul_self_nonneg _
    nlinarith
  set c : ℝ := (1 / 2 : ℝ) * (1 + smoothAbsDeriv (tauVal d hd) (u 0))
  have habs_le : |smoothAbsDeriv (tauVal d hd) (u 0)| ≤ 1 := smoothAbsDeriv_abs_le_one _ _
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith [abs_le.mp habs_le]
  have hc_le : c ≤ 1 := by dsimp [c]; linarith [abs_le.mp habs_le]
  have hbd := (ftildeY_second_deriv_bounds_ball d hd hmem3 w).1
  have h96 : -(96 / 100 : ℝ) * ‖w‖ ^ 2 ≤ c * (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] := by
    have h1 : -(96 / 100 : ℝ) * ‖w‖ ^ 2 ≤ c * (-(96 / 100 : ℝ) * ‖w‖ ^ 2) := by
      have hneg : -(96 / 100 : ℝ) * ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
      nlinarith
    have h2 : c * (-(96 / 100 : ℝ) * ‖w‖ ^ 2) ≤ c * (iteratedFDeriv ℝ 2 (ftildeY d hd) y) ![w, w] :=
      mul_le_mul_of_nonneg_left hbd hc_nonneg
    linarith
  linarith

lemma norm_sq_eq_x0_sq_add_projF (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = (x ⟨0, by omega⟩) ^ 2 + ‖projF d hd x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have heq_sum : (∑ i : Fin d, x i ^ 2) =
      ∑ i : Fin (d - 1 + 1), x (finCongr (by omega : d - 1 + 1 = d) i) ^ 2 :=
    (Equiv.sum_comp (finCongr (by omega : d - 1 + 1 = d)) (fun i : Fin d => x i ^ 2)).symm
  rw [heq_sum, Fin.sum_univ_succ]
  congr 1

lemma inner_eq_x0_v0_add_projF (d : ℕ) (hd : 3 ≤ d) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x v = x ⟨0, by omega⟩ * v ⟨0, by omega⟩ + inner ℝ (projF d hd x) (projF d hd v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have heq_sum : (∑ i : Fin d, inner ℝ (x i) (v i)) =
      ∑ i : Fin (d - 1 + 1),
        inner ℝ (x (finCongr (by omega : d - 1 + 1 = d) i))
          (v (finCongr (by omega : d - 1 + 1 = d) i)) :=
    (Equiv.sum_comp (finCongr (by omega : d - 1 + 1 = d))
      (fun i : Fin d => inner ℝ (x i) (v i))).symm
  rw [heq_sum, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (finCongr (by omega : d - 1 + 1 = d) 0) = ⟨0, by omega⟩ from Fin.ext rfl]
  rw [mul_comm (v ⟨0, by omega⟩) (x ⟨0, by omega⟩)]
  congr 1

lemma onePlusHessianQuad_eq_uClm_of_eventuallyEq (d : ℕ) (hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv0 : v ≠ 0)
    (hev : fGlobal d hd =ᶠ[nhds x] uClm d hd) :
    0 < OMA.S_mo_481633.onePlusHessianQuad d (fGlobal d hd) x v := by
  have hev_f : fderiv ℝ (fGlobal d hd) =ᶠ[nhds x] fderiv ℝ (uClm d hd) :=
    hev.fderiv
  have hfderiv_eq : fderiv ℝ (fGlobal d hd) x = uClm d hd := by
    rw [hev.fderiv_eq, (uClm d hd).fderiv]
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ (fGlobal d hd)) x = 0 := by
    rw [hev_f.fderiv_eq]
    have hconst : fderiv ℝ (uClm d hd) = fun _ => uClm d hd := by
      ext y w; simp [(uClm d hd).fderiv]
    rw [hconst]
    simp
  have h2_eq : (iteratedFDeriv ℝ 2 (fGlobal d hd) x) ![v, v] = 0 := by
    simp [iteratedFDeriv_two_apply, hfderiv2_eq]
  have hgrad_inner : inner ℝ (OMA.S_mo_481633.eucGrad d (fGlobal d hd) x) x = uClm d hd x := by
    rw [OMA.S_mo_481633.eucGrad, InnerProductSpace.toDual_symm_apply, hfderiv_eq]
  rw [OMA.S_mo_481633.onePlusHessianQuad, h2_eq, hgrad_inner]
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : |x ⟨0, by omega⟩| ≤ 1 := by
    simpa [Real.norm_eq_abs, hnx] using PiLp.norm_apply_le x ⟨0, by omega⟩
  have hx1 : |x ⟨1, by omega⟩| ≤ 1 := by
    simpa [Real.norm_eq_abs, hnx] using PiLp.norm_apply_le x ⟨1, by omega⟩
  have hu_lt : uClm d hd x < 1 := by
    have h0 := abs_le.mp hx0
    have h1 := abs_le.mp hx1
    change (1 / 2 : ℝ) * x ⟨1, by omega⟩ - (1 / 50 : ℝ) * x ⟨0, by omega⟩ < 1
    linarith
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  nlinarith

lemma onePlusHessianQuad_pos (d : ℕ) (hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {v : EuclideanSpace ℝ (Fin d)} (_hxv : inner ℝ x v = 0) (hv0 : v ≠ 0) :
    0 < OMA.S_mo_481633.onePlusHessianQuad d (fGlobal d hd) x v := by
  by_cases hproj : deltaVal d hd < ‖projF d hd x‖
  · apply onePlusHessianQuad_eq_uClm_of_eventuallyEq d hd hx hv0
    have hcont : ContinuousAt (fun z => ‖projF d hd z‖) x :=
      continuous_norm.continuousAt.comp (projF d hd).continuous.continuousAt
    filter_upwards [hcont.eventually (Ioi_mem_nhds hproj)] with z hz
    simp [fGlobal, hGlobal_eq_zero_of_gt d hd hz]
  · by_cases hx0_lt : x ⟨0, by omega⟩ < 1 / 4
    · apply onePlusHessianQuad_eq_uClm_of_eventuallyEq d hd hx hv0
      have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => z ⟨0, by omega⟩) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, by omega⟩).continuous.continuousAt
      filter_upwards [hcont.eventually (Iio_mem_nhds hx0_lt)] with z hz
      have hle0 : 4 * z ⟨0, by omega⟩ - 1 ≤ 0 := by linarith
      simp [fGlobal, Real.smoothTransition.zero_of_nonpos hle0]
    · push_neg at hproj hx0_lt
      have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hδ := deltaVal_pos d hd
      have hδ_le := deltaVal_le d hd
      have hsq : (x ⟨0, by omega⟩) ^ 2 + ‖projF d hd x‖ ^ 2 = 1 := by
        rw [← norm_sq_eq_x0_sq_add_projF d hd x, hnx, one_pow]
      have hx0_gt : 1 / 2 < x ⟨0, by omega⟩ := by
        have hproj_sq : ‖projF d hd x‖ ^ 2 ≤ (1 / 800 : ℝ) ^ 2 := by
          have : ‖projF d hd x‖ ≤ 1 / 800 := le_trans hproj hδ_le
          nlinarith [norm_nonneg (projF d hd x)]
        nlinarith
      have hproj2 : ‖projF d hd x‖ < 2 * deltaVal d hd := by linarith
      have hev : fGlobal d hd =ᶠ[nhds x] fun z => uClm d hd z + hGlobal d hd (projF d hd z) := by
        have hcont0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => z ⟨0, by omega⟩) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, by omega⟩).continuous.continuousAt
        filter_upwards [hcont0.eventually (Ioi_mem_nhds hx0_gt)] with z hz
        have hge1 : 1 ≤ 4 * z ⟨0, by omega⟩ - 1 := by linarith
        simp [fGlobal, Real.smoothTransition.one_of_one_le hge1]
      have hfderiv_eq : fderiv ℝ (fGlobal d hd) x =
          (uClm d hd) + (fderiv ℝ (hGlobal d hd) (projF d hd x)).comp (projF d hd) := by
        rw [hev.fderiv_eq]
        have hh := ((hGlobal_contDiff d hd).differentiable (by simp) (projF d hd x)).hasFDerivAt.comp x
          (projF d hd).hasFDerivAt
        exact ((uClm d hd).hasFDerivAt.add hh).fderiv
      have hgrad_x : inner ℝ (OMA.S_mo_481633.eucGrad d (fGlobal d hd) x) x < 0 := by
        have hinner : inner ℝ (OMA.S_mo_481633.eucGrad d (fGlobal d hd) x) x =
            uClm d hd x + fderiv ℝ (hGlobal d hd) (projF d hd x) (projF d hd x) := by
          rw [OMA.S_mo_481633.eucGrad, InnerProductSpace.toDual_symm_apply, hfderiv_eq]
          simp
        rw [hinner]
        have hx1 : |x ⟨1, by omega⟩| ≤ 1 / 800 := by
          have hle := PiLp.norm_apply_le (projF d hd x) ⟨0, by omega⟩
          change ‖x ⟨1, by omega⟩‖ ≤ 1 / 800
          rw [Real.norm_eq_abs] at hle ⊢
          exact le_trans hle (le_trans hproj hδ_le)
        have hu_lt : uClm d hd x ≤ (1 / 2 : ℝ) * (1 / 800) - (1 / 50 : ℝ) * (1 / 2) := by
          have h1 := (abs_le.mp hx1).2
          change (1 / 2 : ℝ) * x ⟨1, by omega⟩ - (1 / 50 : ℝ) * x ⟨0, by omega⟩ ≤ _
          linarith
        have hfd_bd : |fderiv ℝ (hGlobal d hd) (projF d hd x) (projF d hd x)| ≤ (1 / 1000 : ℝ) := by
          have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (hGlobal d hd) (projF d hd x)) (projF d hd x)
          have h2 : ‖fderiv ℝ (hGlobal d hd) (projF d hd x)‖ < 1 / 1000 :=
            hGlobal_fderiv_norm_lt d hd hproj2
          have h3 : ‖projF d hd x‖ ≤ 1 := by
            have := projF_norm_le d hd x; linarith
          rw [← Real.norm_eq_abs]
          nlinarith [norm_nonneg (fderiv ℝ (hGlobal d hd) (projF d hd x)), norm_nonneg (projF d hd x)]
        linarith [(abs_le.mp hfd_bd).2]
      have h2_ge : -(96 / 100 : ℝ) * ‖v‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 (fGlobal d hd) x) ![v, v] := by
        have hline_f := iteratedFDeriv_two_line
          (((fGlobal_contDiff d hd).contDiffAt (x := x)).of_le (WithTop.coe_le_coe.mpr le_top)) v
        have hline_h := iteratedFDeriv_two_line
          (((hGlobal_contDiff d hd).contDiffAt (x := projF d hd x)).of_le (WithTop.coe_le_coe.mpr le_top))
          (projF d hd v)
        have hcont_l : Filter.Tendsto (fun t : ℝ => x + t • v) (nhds 0) (nhds x) := by
          have hca : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
            continuousAt_const.add ((continuousAt_id : ContinuousAt (fun t : ℝ => t) 0).smul continuousAt_const)
          simpa using hca.tendsto
        rcases eventually_nhds_iff.mp hev with ⟨U, hU_eq, hU_open, hxU⟩
        have hev_deriv : ∀ᶠ t in nhds (0 : ℝ),
            deriv (fun s : ℝ => fGlobal d hd (x + s • v)) t =
              uClm d hd v + deriv (fun s : ℝ => hGlobal d hd (projF d hd x + s • projF d hd v)) t := by
          filter_upwards [hcont_l.eventually (hU_open.mem_nhds hxU)] with t ht
          have hev_t : ∀ᶠ s in nhds t,
              fGlobal d hd (x + s • v) =
                (uClm d hd x + s * uClm d hd v) + hGlobal d hd (projF d hd x + s • projF d hd v) := by
            have hct : ContinuousAt (fun s : ℝ => x + s • v) t :=
              continuousAt_const.add ((continuousAt_id : ContinuousAt (fun s : ℝ => s) t).smul continuousAt_const)
            filter_upwards [hct.tendsto.eventually (hU_open.mem_nhds ht)] with s hs
            rw [hU_eq _ hs]
            simp [map_add, map_smul, smul_eq_mul]
          have hd_lin : HasDerivAt (fun s : ℝ => uClm d hd x + s * uClm d hd v) (uClm d hd v) t := by
            simpa using ((hasDerivAt_id t).mul_const (uClm d hd v)).const_add (uClm d hd x)
          have hd_h : HasDerivAt (fun s : ℝ => hGlobal d hd (projF d hd x + s • projF d hd v))
              (fderiv ℝ (hGlobal d hd) (projF d hd x + t • projF d hd v) (projF d hd v)) t := by
            have hd' := ((hGlobal_contDiff d hd).differentiable (by simp)
              (projF d hd x + t • projF d hd v)).hasFDerivAt
            have hl : HasDerivAt (fun s : ℝ => projF d hd x + s • projF d hd v) (projF d hd v) t := by
              simpa using ((hasDerivAt_id t).smul_const (projF d hd v)).const_add (projF d hd x)
            exact hd'.comp_hasDerivAt t hl
          have hd_sum : HasDerivAt
              (fun s : ℝ => (uClm d hd x + s * uClm d hd v) + hGlobal d hd (projF d hd x + s • projF d hd v))
              (uClm d hd v + fderiv ℝ (hGlobal d hd) (projF d hd x + t • projF d hd v) (projF d hd v)) t :=
            hd_lin.add hd_h
          have hd_tot := hd_sum.congr_of_eventuallyEq hev_t
          rw [hd_tot.deriv, hd_h.deriv]
        have hderiv_rhs : HasDerivAt (fun t : ℝ =>
              uClm d hd v + deriv (fun s : ℝ => hGlobal d hd (projF d hd x + s • projF d hd v)) t)
            ((iteratedFDeriv ℝ 2 (hGlobal d hd) (projF d hd x)) ![projF d hd v, projF d hd v]) 0 := by
          simpa using hline_h.const_add (uClm d hd v)
        have heq_d2 := hline_f.unique (hderiv_rhs.congr_of_eventuallyEq hev_deriv)
        rw [heq_d2]
        have hlo := hGlobal_second_deriv_lower d hd hproj2 (projF d hd v)
        have hle_v : ‖projF d hd v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          have := projF_norm_le d hd v
          nlinarith [norm_nonneg (projF d hd v), norm_nonneg v]
        nlinarith
      rw [OMA.S_mo_481633.onePlusHessianQuad]
      have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      nlinarith

noncomputable def goodSet (d : ℕ) (hd : 3 ≤ d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    0 < x ⟨0, by omega⟩ ∧ ‖projF d hd x‖ < deltaVal d hd / 30}

lemma inner_single_left_euc {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) y = y i := by
  rw [PiLp.inner_apply]
  have heq : (∑ j : Fin d, inner ℝ (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ) j) (y j)) =
      ∑ j : Fin d, if j = i then y i else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [heq, Finset.sum_ite_eq' Finset.univ i (fun _ => y i)]
  simp

lemma toDual_symm_proj_euc {d : ℕ} (i : Fin d) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (EuclideanSpace.proj i) =
      EuclideanSpace.single i (1 : ℝ) := by
  apply ext_inner_right ℝ
  intro y
  rw [InnerProductSpace.toDual_symm_apply, inner_single_left_euc]
  rfl

lemma goodSet_sphereGrad_eq (d : ℕ) (hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ goodSet d hd) :
    OMA.S_mo_481633.sphereGrad d (fGlobal d hd) x =
      OMA.S_mo_481633.sphereGrad d (fun z => flocY d hd (projF d hd z)) x := by
  rcases hx with ⟨hx_sph, hx0_pos, hproj_lt⟩
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  have hδ := deltaVal_pos d hd
  have hδ_le := deltaVal_le d hd
  have hproj_num : ‖projF d hd x‖ < 1 / 24000 := by linarith
  have hsq : (x ⟨0, by omega⟩) ^ 2 + ‖projF d hd x‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_x0_sq_add_projF d hd x, hnx, one_pow]
  have hx0_gt : 1 / 2 < x ⟨0, by omega⟩ := by
    have hp2 : ‖projF d hd x‖ ^ 2 < (1 / 24000 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (projF d hd x)]
    nlinarith
  have hx1_lt : |x ⟨1, by omega⟩| < 1 / 24000 := by
    have hle := PiLp.norm_apply_le (projF d hd x) ⟨0, by omega⟩
    rw [projF_apply, Real.norm_eq_abs] at hle
    linarith
  have hx2_lt : |x ⟨2, by omega⟩| < 1 / 24000 := by
    have hle := PiLp.norm_apply_le (projF d hd x) ⟨1, by omega⟩
    rw [projF_apply, Real.norm_eq_abs] at hle
    linarith
  let wDiff : EuclideanSpace ℝ (Fin d) → ℝ := fun z => uClm d hd z - uY d hd (projF d hd z)
  let flocX : EuclideanSpace ℝ (Fin d) → ℝ := fun z => flocY d hd (projF d hd z)
  have hev_f : fGlobal d hd =ᶠ[nhds x]
      fun z => flocX z + wDiff z + (MVal d hd - 1 / 50) := by
    have hcont0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => z ⟨0, by omega⟩) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, by omega⟩).continuous.continuousAt
    have hcontp : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => ‖projF d hd z‖) x :=
      continuous_norm.continuousAt.comp (projF d hd).continuous.continuousAt
    filter_upwards [hcont0.eventually (Ioi_mem_nhds hx0_gt), hcontp.eventually (Iio_mem_nhds hproj_lt)] with z hz0 hzp
    have hge1 : 1 ≤ 4 * z ⟨0, by omega⟩ - 1 := by linarith
    simp only [fGlobal, Real.smoothTransition.one_of_one_le hge1, one_mul,
      hGlobal_eq_ftildeY_add_M_of_le d hd hzp.le, ftildeY, flocX, wDiff]
    ring
  have hrad_y_pos : 0 < 1 - ‖projF d hd x‖ ^ 2 := by
    nlinarith [norm_nonneg (projF d hd x)]
  have hsqrt_y : Real.sqrt (1 - ‖projF d hd x‖ ^ 2) = x ⟨0, by omega⟩ := by
    have : 1 - ‖projF d hd x‖ ^ 2 = (x ⟨0, by omega⟩) ^ 2 := by linarith
    rw [this, Real.sqrt_sq hx0_pos.le]
  have hwDiff_tang : ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ x v = 0 →
      fderiv ℝ wDiff x v = 0 := by
    intro v hxv
    have hw_eq : wDiff = fun z => (1 / 50 : ℝ) * (Real.sqrt (1 - ‖projF d hd z‖ ^ 2) - z ⟨0, by omega⟩) := by
      ext z
      change (1 / 2 : ℝ) * z ⟨1, by omega⟩ - (1 / 50 : ℝ) * z ⟨0, by omega⟩ -
          ((1 / 2 : ℝ) * projF d hd z ⟨0, by omega⟩ - (1 / 50 : ℝ) * Real.sqrt (1 - ‖projF d hd z‖ ^ 2)) =
        (1 / 50 : ℝ) * (Real.sqrt (1 - ‖projF d hd z‖ ^ 2) - z ⟨0, by omega⟩)
      rw [projF_apply]
      ring
    have hnorm_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ‖projF d hd z‖ ^ 2)
        ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (projF d hd x)).comp
          (projF d hd)) x := by
      have hi := ((projF d hd).hasFDerivAt (x := x)).inner (𝕜 := ℝ) ((projF d hd).hasFDerivAt (x := x))
      have heq_f : (fun z => inner ℝ (projF d hd z) (projF d hd z)) = fun z => ‖projF d hd z‖ ^ 2 := by
        ext z; exact real_inner_self_eq_norm_sq _
      rw [heq_f] at hi
      refine hi.congr_fderiv ?_
      ext w
      simp [real_inner_comm]
      ring
    have h1sub : HasFDerivAt (fun z => 1 - ‖projF d hd z‖ ^ 2)
        (-((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (projF d hd x)).comp
          (projF d hd))) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub hnorm_fd).congr_fderiv (by ext w; simp)
    have hsq_fd := h1sub.sqrt hrad_y_pos.ne'
    have hx0_fd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨0, by omega⟩).hasFDerivAt (x := x)
    have htot : HasFDerivAt wDiff
        ((1 / 50 : ℝ) • ((1 / (2 * Real.sqrt (1 - ‖projF d hd x‖ ^ 2))) •
            (-((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (projF d hd x)).comp
              (projF d hd))) -
          EuclideanSpace.proj ⟨0, by omega⟩)) x := by
      refine ((hsq_fd.sub hx0_fd).const_mul (1 / 50 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => ?_)
      rw [hw_eq]
      rfl
    rw [htot.fderiv]
    have hxv' : x ⟨0, by omega⟩ * v ⟨0, by omega⟩ + inner ℝ (projF d hd x) (projF d hd v) = 0 := by
      rw [← inner_eq_x0_v0_add_projF d hd x v, hxv]
    change (1 / 50 : ℝ) * ((1 / (2 * Real.sqrt (1 - ‖projF d hd x‖ ^ 2))) *
        (-((2 : ℝ) * inner ℝ (projF d hd x) (projF d hd v))) - v ⟨0, by omega⟩) = 0
    rw [hsqrt_y]
    have hip : inner ℝ (projF d hd x) (projF d hd v) = -(x ⟨0, by omega⟩ * v ⟨0, by omega⟩) := by linarith
    rw [hip]
    field_simp [hx0_pos.ne']
    ring
  have hg_diff : DifferentiableAt ℝ (fGlobal d hd) x :=
    ((fGlobal_contDiff d hd).differentiable (by simp) x)
  have hθ_at : DifferentiableAt ℝ (fun z => θy d hd (projF d hd z)) x := by
    have harc : DifferentiableAt ℝ Real.arcsin (x ⟨2, by omega⟩) :=
      (Real.hasDerivAt_arcsin (by linarith [abs_lt.mp hx2_lt]) (by linarith [abs_lt.mp hx2_lt])).differentiableAt
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩).differentiableAt (x := x)
    have hcomp := DifferentiableAt.comp (g := Real.arcsin) x harc hp2
    exact (differentiableAt_const _).sub hcomp
  have hφ_at : DifferentiableAt ℝ (fun z => φy d hd (projF d hd z)) x := by
    have h0sq : (x ⟨1, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hx1_lt]
    have h1sq : (x ⟨2, by omega⟩) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hx2_lt]
    have hrad : 0 < 1 - (x ⟨1, by omega⟩) ^ 2 - (x ⟨2, by omega⟩) ^ 2 := by linarith
    have hp1_fd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩).hasFDerivAt (x := x)
    have hp2_fd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩).hasFDerivAt (x := x)
    have hsq_fd := (((hasFDerivAt_const (1 : ℝ) x).sub (hp1_fd.pow 2)).sub (hp2_fd.pow 2)).sqrt hrad.ne'
    have hinv_fd := ((hasDerivAt_id (Real.sqrt (1 - (x ⟨1, by omega⟩) ^ 2 - (x ⟨2, by omega⟩) ^ 2))).inv
      (Real.sqrt_pos.mpr hrad).ne').hasFDerivAt.comp x hsq_fd
    have hdiv : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin d) =>
          z ⟨1, by omega⟩ / Real.sqrt (1 - (z ⟨1, by omega⟩) ^ 2 - (z ⟨2, by omega⟩) ^ 2)) x :=
      ((hp1_fd.mul hinv_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => (div_eq_mul_inv _ _).symm)).differentiableAt
    have harct : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin d) =>
          Real.arctan (z ⟨1, by omega⟩ / Real.sqrt (1 - (z ⟨1, by omega⟩) ^ 2 - (z ⟨2, by omega⟩) ^ 2))) x :=
      (Real.differentiableAt_arctan _).comp x hdiv
    simpa [φy, projF_apply] using harct
  have hA_at : DifferentiableAt ℝ (fun z => AFun (θy d hd (projF d hd z))) x := by
    have hspec := Classical.choose_spec AFun_eventually_contDiff
    have hproj_ball : projF d hd x ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖projF d hd x‖ < 3 * deltaVal d hd
      linarith
    have hθ_ball := (Classical.choose_spec (delta_spec d hd)).2.2.2.1 (projF d hd x) hproj_ball |>.1
    exact (hspec.2.2 _ hθ_ball).1.differentiableAt.comp x hθ_at
  have hfloc_at : DifferentiableAt ℝ flocX x :=
    hA_at.add ((differentiableAt_const _).mul hφ_at)
  have hw_at : DifferentiableAt ℝ wDiff x := by
    have hconst : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin d) => MVal d hd - 1 / 50) x :=
      differentiableAt_const _
    have hf_eq : DifferentiableAt ℝ (fun z => flocX z + wDiff z + (MVal d hd - 1 / 50)) x :=
      hg_diff.congr_of_eventuallyEq hev_f.symm
    have heq : wDiff = fun z => (flocX z + wDiff z + (MVal d hd - 1 / 50)) - flocX z - (MVal d hd - 1 / 50) := by
      ext z; ring
    rw [heq]
    exact (hf_eq.sub hfloc_at).sub hconst
  have hfd_f : fderiv ℝ (fGlobal d hd) x = fderiv ℝ flocX x + fderiv ℝ wDiff x := by
    rw [hev_f.fderiv_eq, fderiv_add_const,
      show (fun z => flocX z + wDiff z) = flocX + wDiff from rfl, fderiv_add hfloc_at hw_at]
  have ht1 : inner ℝ x (OMA.S_mo_481633.sphereGrad d (fGlobal d hd) x) = 0 := by
    rw [OMA.S_mo_481633.sphereGrad, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hnx, one_pow, mul_one, real_inner_comm x (OMA.S_mo_481633.eucGrad d (fGlobal d hd) x), sub_self]
  have ht2 : inner ℝ x (OMA.S_mo_481633.sphereGrad d flocX x) = 0 := by
    rw [OMA.S_mo_481633.sphereGrad, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hnx, one_pow, mul_one, real_inner_comm x (OMA.S_mo_481633.eucGrad d flocX x), sub_self]
  set g1 := OMA.S_mo_481633.sphereGrad d (fGlobal d hd) x
  set g2 := OMA.S_mo_481633.sphereGrad d flocX x
  have hdiff_perp : inner ℝ x (g1 - g2) = 0 := by
    rw [inner_sub_right, ht1, ht2, sub_zero]
  have hnorm0 : inner ℝ (g1 - g2) (g1 - g2) = 0 := by
    have hsub_eq : ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ x w = 0 →
        inner ℝ (g1 - g2) w = 0 := by
      intro w hxw
      have hg1w : inner ℝ g1 w = fderiv ℝ (fGlobal d hd) x w := by
        simp only [g1, OMA.S_mo_481633.sphereGrad, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real]
        rw [hxw, mul_zero, sub_zero, OMA.S_mo_481633.eucGrad, InnerProductSpace.toDual_symm_apply]
      have hg2w : inner ℝ g2 w = fderiv ℝ flocX x w := by
        simp only [g2, OMA.S_mo_481633.sphereGrad, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real]
        rw [hxw, mul_zero, sub_zero, OMA.S_mo_481633.eucGrad, InnerProductSpace.toDual_symm_apply]
      rw [inner_sub_left, hg1w, hg2w, hfd_f, add_apply, hwDiff_tang w hxw, add_zero, sub_self]
    exact hsub_eq (g1 - g2) hdiff_perp
  rw [real_inner_self_eq_norm_sq] at hnorm0
  have hn0 : ‖g1 - g2‖ = 0 := by nlinarith [norm_nonneg (g1 - g2)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

lemma goodSet_sphereGrad_props (d : ℕ) (hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ goodSet d hd) :
    let θ := θy d hd (projF d hd x)
    ∃ g : EuclideanSpace ℝ (Fin d),
      OMA.S_mo_481633.sphereGrad d (fGlobal d hd) x = g ∧
      inner ℝ x g = 0 ∧
      ‖g‖ = rFun θ (vFun θ) ∧
      g ⟨2, by omega⟩ = -vFun θ * Real.sin θ ∧
      |g ⟨0, by omega⟩| < 1 / 100 ∧
      ‖g‖ < 3 / 4 ∧
      GFun (θ, vFun θ) = 0 ∧
      x ⟨2, by omega⟩ = Real.cos θ ∧
      (99 / 100 : ℝ) < x ⟨0, by omega⟩ ∧
      rFun θ (vFun θ) ≠ 0 := by
  have hgrad_eq := goodSet_sphereGrad_eq d hd hx
  rcases hx with ⟨hx_sph, _hx0_pos, hproj_lt⟩
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  have hδ := deltaVal_pos d hd
  have hδ_le := deltaVal_le d hd
  have hproj_num : ‖projF d hd x‖ < 1 / 24000 := by
    linarith only [hproj_lt, hδ_le]
  have hsq : (x ⟨0, by omega⟩) ^ 2 + ‖projF d hd x‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_x0_sq_add_projF d hd x, hnx, one_pow]
  have hx0_gt99 : (99 / 100 : ℝ) < x ⟨0, by omega⟩ := by
    have hp2 : ‖projF d hd x‖ ^ 2 < (1 / 24000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hproj_num (norm_nonneg _) (by norm_num)
    have hx0_sq : (99 / 100 : ℝ) ^ 2 < (x ⟨0, by omega⟩) ^ 2 := by linarith
    exact (sq_lt_sq₀ (by norm_num) _hx0_pos.le).mp hx0_sq
  have hx1_lt : |x ⟨1, by omega⟩| < 1 / 24000 := by
    have hle := PiLp.norm_apply_le (projF d hd x) ⟨0, by omega⟩
    rw [projF_apply, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hproj_num
  have hx2_lt : |x ⟨2, by omega⟩| < 1 / 24000 := by
    have hle := PiLp.norm_apply_le (projF d hd x) ⟨1, by omega⟩
    rw [projF_apply, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hproj_num
  let flocX : EuclideanSpace ℝ (Fin d) → ℝ := fun z => flocY d hd (projF d hd z)
  set u : ℝ := x ⟨1, by omega⟩
  set v : ℝ := x ⟨2, by omega⟩
  set θ : ℝ := θy d hd (projF d hd x)
  have hu2_lt : u ^ 2 < (1 / 24000 : ℝ) ^ 2 := by
    rw [← sq_abs u]
    exact pow_lt_pow_left₀ hx1_lt (abs_nonneg u) (by norm_num)
  have hv2_lt : v ^ 2 < (1 / 24000 : ℝ) ^ 2 := by
    rw [← sq_abs v]
    exact pow_lt_pow_left₀ hx2_lt (abs_nonneg v) (by norm_num)
  have hv_abs1 : |v| < 1 := lt_trans hx2_lt (by norm_num)
  have hcos_θ : Real.cos θ = v := by
    change Real.cos (Real.pi / 2 - Real.arcsin v) = v
    rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (abs_lt.mp hv_abs1).1.le (abs_lt.mp hv_abs1).2.le]
  have hsin_θ : Real.sin θ = Real.sqrt (1 - v ^ 2) := by
    change Real.sin (Real.pi / 2 - Real.arcsin v) = Real.sqrt (1 - v ^ 2)
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
  have h1mv_pos : 0 < 1 - v ^ 2 := by linarith
  have hsin_pos : 0 < Real.sin θ := by rw [hsin_θ]; exact Real.sqrt_pos.mpr h1mv_pos
  have hsin_sq : Real.sin θ ^ 2 = 1 - v ^ 2 := by rw [hsin_θ, Real.sq_sqrt h1mv_pos.le]
  set s : ℝ := Real.sqrt (1 - u ^ 2 - v ^ 2)
  have hs_in_pos : 0 < 1 - u ^ 2 - v ^ 2 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_in_pos
  have hs_sq : s ^ 2 = 1 - u ^ 2 - v ^ 2 := Real.sq_sqrt hs_in_pos.le
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)
  let Lθ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (-1 / Real.sin θ) • EuclideanSpace.proj ⟨2, by omega⟩
  have hLθ : HasFDerivAt (fun z => θy d hd (projF d hd z)) Lθ x := by
    have harc : HasDerivAt Real.arcsin (1 / Real.sin θ) v := by
      rw [hsin_θ]
      exact Real.hasDerivAt_arcsin (abs_lt.mp hv_abs1).1.ne' (abs_lt.mp hv_abs1).2.ne
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩).hasFDerivAt (x := x)
    have hc := (harc.hasFDerivAt.comp x hp2).const_sub (Real.pi / 2)
    refine hc.congr_fderiv ?_
    ext w
    simp [Lθ]
    ring
  let Lφ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / s) • EuclideanSpace.proj ⟨1, by omega⟩ +
      ((u * v) / (s * (1 - v ^ 2))) • EuclideanSpace.proj ⟨2, by omega⟩
  have hLφ : HasFDerivAt (fun z => φy d hd (projF d hd z)) Lφ x := by
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩).hasFDerivAt (x := x)
    have h1sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (z ⟨1, by omega⟩) ^ 2)
        ((2 * u) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩) x := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩).hasFDerivAt (x := x)).pow 2
      refine this.congr_fderiv ?_
      ext w; simp [u]
    have h2sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (z ⟨2, by omega⟩) ^ 2)
        ((2 * v) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩) x := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩).hasFDerivAt (x := x)).pow 2
      refine this.congr_fderiv ?_
      ext w; simp [v]
    have hrad_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
          1 - (z ⟨1, by omega⟩) ^ 2 - (z ⟨2, by omega⟩) ^ 2)
        (-((2 * u) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩) -
          (2 * v) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩) x := by
      exact ((hasFDerivAt_const (1 : ℝ) x).sub h1sq).sub h2sq |>.congr_fderiv (by ext w; simp)
    have hsq_fd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) => Real.sqrt (1 - (z ⟨1, by omega⟩) ^ 2 - (z ⟨2, by omega⟩) ^ 2))
        ((1 / (2 * s)) • (-((2 * u) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩) -
          (2 * v) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩)) x := by
      simpa [s] using hrad_fd.sqrt hs_in_pos.ne'
    have hinv_fd := ((hasDerivAt_id s).inv hs_pos.ne').hasFDerivAt.comp x hsq_fd
    have hmul_fd := hp1.mul hinv_fd
    have hquot_fd : HasFDerivAt (fun z => z ⟨1, by omega⟩ / Real.sqrt (1 - (z ⟨1, by omega⟩) ^ 2 - (z ⟨2, by omega⟩) ^ 2))
        (x ⟨1, by omega⟩ • (-(s ^ 2)⁻¹ • ((2 * s)⁻¹ • (-((2 * u) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩) -
            (2 * v) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨2, by omega⟩))) +
          s⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) ⟨1, by omega⟩) x := by
      refine (hmul_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
        (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
      ext w
      simp [s, one_div]
      ring
    have harct_fd := (Real.hasDerivAt_arctan (u / s)).hasFDerivAt.comp x hquot_fd
    refine harct_fd.congr_fderiv ?_
    ext w
    simp [Lφ]
    have hden_ne : s ^ 2 + u ^ 2 ≠ 0 := by linarith only [hs_sq, h1mv_pos]
    have h1mv_ne : 1 - v ^ 2 ≠ 0 := h1mv_pos.ne'
    have hu_eq : x ⟨1, by omega⟩ = u := rfl
    rw [hu_eq]
    field_simp [hs_pos.ne', hden_ne, h1mv_ne]
    rw [hs_sq]
    ring
  have hproj_ball : projF d hd x ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * deltaVal d hd) :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_trans hproj_lt (by linarith only [hδ]))
  have hLfloc : HasFDerivAt flocX (vFun θ • Lθ + (1 / 2 : ℝ) • Lφ) x := by
    have hspec := Classical.choose_spec AFun_eventually_contDiff
    have hθ_ball := (Classical.choose_spec (delta_spec d hd)).2.2.2.1 (projF d hd x) hproj_ball |>.1
    have hA_fd := (hspec.2.2 θ hθ_ball).1.hasFDerivAt.comp x hLθ
    refine ((hA_fd.add (hLφ.const_mul (1 / 2 : ℝ))).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    ext w; simp; ring
  have heuc_floc : OMA.S_mo_481633.eucGrad d flocX x =
      vFun θ • ((-1 / Real.sin θ) • e₂) +
        (1 / 2 : ℝ) • ((1 / s) • e₁ + ((u * v) / (s * (1 - v ^ 2))) • e₂) := by
    rw [OMA.S_mo_481633.eucGrad, hLfloc.fderiv]
    dsimp only [Lθ, Lφ]
    rw [map_add, map_smul, map_smul, toDual_symm_proj_euc, map_smul, map_add, map_smul, map_smul,
      toDual_symm_proj_euc, toDual_symm_proj_euc]
  let gθ : EuclideanSpace ℝ (Fin d) := (-1 / Real.sin θ) • e₂ + (v / Real.sin θ) • x
  let gφ : EuclideanSpace ℝ (Fin d) :=
    (1 / s) • e₁ + ((u * v) / (s * (1 - v ^ 2))) • e₂ - (u / (s * (1 - v ^ 2))) • x
  let g : EuclideanSpace ℝ (Fin d) := vFun θ • gθ + (1 / 2 : ℝ) • gφ
  have hg_eq : OMA.S_mo_481633.sphereGrad d (fGlobal d hd) x = g := by
    rw [hgrad_eq]
    dsimp only [OMA.S_mo_481633.sphereGrad]
    change OMA.S_mo_481633.eucGrad d flocX x -
      inner ℝ (OMA.S_mo_481633.eucGrad d flocX x) x • x = g
    rw [heuc_floc]
    have hie1 : inner ℝ e₁ x = u := inner_single_left_euc _ x
    have hie2 : inner ℝ e₂ x = v := inner_single_left_euc _ x
    have hinner_val : inner ℝ
        (vFun θ • ((-1 / Real.sin θ) • e₂) +
          (1 / 2 : ℝ) • ((1 / s) • e₁ + ((u * v) / (s * (1 - v ^ 2))) • e₂)) x =
        vFun θ * (-v / Real.sin θ) + (1 / 2 : ℝ) * (u / (s * (1 - v ^ 2))) := by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hie1, hie2]
      field_simp [hsin_pos.ne', hs_pos.ne', h1mv_pos.ne']
      ring
    rw [hinner_val]
    ext i
    simp [g, gθ, gφ]
    ring
  have hie11 : inner ℝ e₁ e₁ = (1 : ℝ) := by simp [e₁, inner_single_left_euc]
  have hie22 : inner ℝ e₂ e₂ = (1 : ℝ) := by simp [e₂, inner_single_left_euc]
  have hie12 : inner ℝ e₁ e₂ = (0 : ℝ) := by simp [e₁, e₂, inner_single_left_euc]
  have hie21 : inner ℝ e₂ e₁ = (0 : ℝ) := by simp [e₁, e₂, inner_single_left_euc]
  have hie1x : inner ℝ e₁ x = u := inner_single_left_euc _ x
  have hie2x : inner ℝ e₂ x = v := inner_single_left_euc _ x
  have hixe1 : inner ℝ x e₁ = u := by rw [real_inner_comm, hie1x]
  have hixe2 : inner ℝ x e₂ = v := by rw [real_inner_comm, hie2x]
  have hixx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hnx, one_pow]
  have higθθ : inner ℝ gθ gθ = 1 := by
    simp only [gθ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hie22, hie2x, hixe2, hixx]
    field_simp [hsin_pos.ne']
    rw [hsin_sq]; ring
  have higθφ : inner ℝ gθ gφ = 0 := by
    simp only [gθ, gφ, inner_add_left, inner_sub_right, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hie21, hie22, hie2x, hixe1, hixe2, hixx]
    field_simp [hsin_pos.ne', hs_pos.ne', h1mv_pos.ne']
    ring
  have higφθ : inner ℝ gφ gθ = 0 := by rw [real_inner_comm, higθφ]
  have higφφ : inner ℝ gφ gφ = 1 / Real.sin θ ^ 2 := by
    simp only [gφ, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hie11, hie12, hie21, hie22,
      hie1x, hie2x, hixe1, hixe2, hixx]
    field_simp [hs_pos.ne', h1mv_pos.ne', hsin_pos.ne']
    rw [hsin_sq, hs_sq]
    ring
  have hnorm_g : ‖g‖ = rFun θ (vFun θ) := by
    have hg2 : ‖g‖ ^ 2 = rFun θ (vFun θ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hir : inner ℝ g g = (vFun θ) ^ 2 + (1 / (2 * Real.sin θ)) ^ 2 := by
        simp only [g, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, higθθ, higθφ, higφθ, higφφ]
        ring
      rw [hir, rFun, Real.sq_sqrt (by positivity), div_div]
    exact (sq_eq_sq₀ (norm_nonneg g) (Real.sqrt_nonneg _)).mp hg2
  have hg2_coord : g ⟨2, by omega⟩ = -vFun θ * Real.sin θ := by
    have he1_2 : e₁ ⟨2, by omega⟩ = 0 := by simp [e₁, PiLp.single_apply]
    have he2_2 : e₂ ⟨2, by omega⟩ = 1 := by simp [e₂, PiLp.single_apply]
    have hx2_eq : x ⟨2, by omega⟩ = v := rfl
    simp only [g, gθ, gφ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      he1_2, he2_2, hx2_eq]
    field_simp [hsin_pos.ne', hs_pos.ne', h1mv_pos.ne']
    rw [hsin_sq]
    ring
  have hG_zero : GFun (θ, vFun θ) = 0 := by
    have hspec := Classical.choose_spec AFun_eventually_contDiff
    have hθ_ball : θ ∈ Metric.ball (Real.pi / 2) (Classical.choose AFun_eventually_contDiff) :=
      (Classical.choose_spec (delta_spec d hd)).2.2.2.1 (projF d hd x)
        (by rw [Metric.mem_ball, dist_zero_right]; change ‖projF d hd x‖ < 3 * deltaVal d hd; linarith) |>.1
    exact (hspec.2.2 θ hθ_ball).2
  have hgx : inner ℝ x g = 0 := by
    rw [← hg_eq, OMA.S_mo_481633.sphereGrad, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hnx, one_pow, mul_one,
      real_inner_comm x (OMA.S_mo_481633.eucGrad d (fGlobal d hd) x), sub_self]
  have hv_abs : |vFun θ| < 1 / 10 :=
    vFun_theta_abs_lt d hd
      (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_trans hproj_lt (by linarith only [hδ])))
  have hsin_gt : (9 / 10 : ℝ) < Real.sin θ := by
    have hsq1 : (9 / 10 : ℝ) ^ 2 < Real.sin θ ^ 2 := by
      linarith only [hsin_sq, hv2_lt]
    exact (sq_lt_sq₀ (by norm_num) hsin_pos.le).mp hsq1
  have hr_pos : 0 < vFun θ ^ 2 + (1 / 2 / Real.sin θ) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (div_pos (by norm_num) hsin_pos))
  have hr_ne : rFun θ (vFun θ) ≠ 0 := by
    rw [rFun]
    exact (Real.sqrt_pos.mpr hr_pos).ne'
  have hnorm_g_lt : ‖g‖ < 3 / 4 := by
    have hsq_g : ‖g‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [hnorm_g, rFun, Real.sq_sqrt hr_pos.le]
      have hv2 : vFun θ ^ 2 < 1 / 100 := by
        rw [← sq_abs (vFun θ)]
        exact (pow_lt_pow_left₀ hv_abs (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hs2 : (1 / 2 / Real.sin θ) ^ 2 < (1 / 2 / (9 / 10 : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hsin_gt)
          (div_nonneg (by norm_num) hsin_pos.le) (by norm_num)
      norm_num at hs2
      linarith only [hv2, hs2]
    exact (sq_lt_sq₀ (norm_nonneg g) (by norm_num)).mp hsq_g
  have hg0_eq : g ⟨0, by omega⟩ =
      (vFun θ * (v / Real.sin θ) - (1 / 2 : ℝ) * (u / (s * (1 - v ^ 2)))) * x ⟨0, by omega⟩ := by
    have he1_0 : e₁ ⟨0, by omega⟩ = 0 := by simp [e₁, PiLp.single_apply]
    have he2_0 : e₂ ⟨0, by omega⟩ = 0 := by simp [e₂, PiLp.single_apply]
    simp [g, gθ, gφ, he1_0, he2_0]; ring
  have hs_gt : (9 / 10 : ℝ) < s := by
    have : (9 / 10 : ℝ) ^ 2 < 1 - u ^ 2 - v ^ 2 := by
      linarith only [hu2_lt, hv2_lt]
    rw [← hs_sq] at this
    exact (sq_lt_sq₀ (by norm_num) hs_pos.le).mp this
  have hg0_abs : |g ⟨0, by omega⟩| < 1 / 100 := by
    rw [hg0_eq, abs_mul]
    have hx0_le1 : |x ⟨0, by omega⟩| ≤ 1 := by
      simpa [Real.norm_eq_abs, hnx] using PiLp.norm_apply_le x ⟨0, by omega⟩
    have hterm1 : |vFun θ * (v / Real.sin θ)| < 1 / 200 := by
      rw [abs_mul, abs_div, abs_of_pos hsin_pos]
      have hv_div : |v| / Real.sin θ < (1 / 24000 : ℝ) / (9 / 10) := by
        calc |v| / Real.sin θ < (1 / 24000 : ℝ) / Real.sin θ :=
              div_lt_div_of_pos_right hx2_lt hsin_pos
          _ < (1 / 24000 : ℝ) / (9 / 10) :=
              div_lt_div_of_pos_left (by norm_num) (by norm_num) hsin_gt
      have h1 : |vFun θ| * (|v| / Real.sin θ) ≤ (1 / 10 : ℝ) * ((1 / 24000 : ℝ) / (9 / 10)) :=
        mul_le_mul hv_abs.le hv_div.le (div_nonneg (abs_nonneg v) hsin_pos.le) (by norm_num)
      linarith only [h1]
    have hterm2 : |(1 / 2 : ℝ) * (u / (s * (1 - v ^ 2)))| < 1 / 200 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div,
        abs_of_pos (mul_pos hs_pos h1mv_pos)]
      have hden_gt : (8 / 10 : ℝ) < s * (1 - v ^ 2) := by
        have h1mv : (99 / 100 : ℝ) < 1 - v ^ 2 := by linarith only [hv2_lt]
        have hm := mul_lt_mul hs_gt h1mv.le (by norm_num) hs_pos.le
        linarith only [hm]
      have hu_div : |u| / (s * (1 - v ^ 2)) < (1 / 24000 : ℝ) / (8 / 10) := by
        calc |u| / (s * (1 - v ^ 2)) < (1 / 24000 : ℝ) / (s * (1 - v ^ 2)) :=
              div_lt_div_of_pos_right hx1_lt (mul_pos hs_pos h1mv_pos)
          _ < (1 / 24000 : ℝ) / (8 / 10) :=
              div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_gt
      linarith only [hu_div]
    have htri : |vFun θ * (v / Real.sin θ) - (1 / 2 : ℝ) * (u / (s * (1 - v ^ 2)))| ≤
        |vFun θ * (v / Real.sin θ)| + |(1 / 2 : ℝ) * (u / (s * (1 - v ^ 2)))| :=
      abs_sub _ _
    have hprod_le := mul_le_mul_of_nonneg_left hx0_le1
      (abs_nonneg (vFun θ * (v / Real.sin θ) - (1 / 2 : ℝ) * (u / (s * (1 - v ^ 2)))))
    linarith only [hterm1, hterm2, htri, hprod_le]
  exact ⟨g, hg_eq, hgx, hnorm_g, hg2_coord, hg0_abs, hnorm_g_lt, hG_zero, hcos_θ.symm, hx0_gt99, hr_ne⟩

lemma goodSet_transportMap_props (d : ℕ) (hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ goodSet d hd) :
    OMA.S_mo_481633.transportMap d (fGlobal d hd) x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      (OMA.S_mo_481633.transportMap d (fGlobal d hd) x) ⟨2, by omega⟩ = 0 ∧
      (1 / 2 : ℝ) ≤ (OMA.S_mo_481633.transportMap d (fGlobal d hd) x) ⟨0, by omega⟩ := by
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
  have hixx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hnx, one_pow]
  obtain ⟨g, hg_eq, hgx, hnorm_g, hg2_coord, hg0_abs, hnorm_g_lt, hG_zero, hx2_cos, hx0_gt99, hr_ne⟩ :=
    goodSet_sphereGrad_props d hd hx
  set θ := θy d hd (projF d hd x)
  have htrans_sph : OMA.S_mo_481633.transportMap d (fGlobal d hd) x ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hgx' : inner ℝ g x = 0 := by rw [real_inner_comm, hgx]
    have hsq_exp : ‖OMA.S_mo_481633.transportMap d (fGlobal d hd) x‖ ^ 2 = 1 := by
      rw [OMA.S_mo_481633.transportMap, OMA.S_mo_481633.sphereExp, hg_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hixx, hgx, hgx', real_inner_self_eq_norm_sq]
      by_cases hn0 : ‖g‖ = 0
      · simp [hn0]
      · have hsinc : Real.sinc ‖g‖ * ‖g‖ = Real.sin ‖g‖ := by
          rw [Real.sinc_of_ne_zero hn0, div_mul_cancel₀ _ hn0]
        calc Real.cos ‖g‖ * (Real.cos ‖g‖ * 1 + Real.sinc ‖g‖ * 0) +
                Real.sinc ‖g‖ * (Real.cos ‖g‖ * 0 + Real.sinc ‖g‖ * ‖g‖ ^ 2)
            = Real.cos ‖g‖ ^ 2 + (Real.sinc ‖g‖ * ‖g‖) ^ 2 := by ring
          _ = Real.cos ‖g‖ ^ 2 + Real.sin ‖g‖ ^ 2 := by rw [hsinc]
          _ = 1 := Real.cos_sq_add_sin_sq ‖g‖
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq_exp)
  have htrans_2 : (OMA.S_mo_481633.transportMap d (fGlobal d hd) x) ⟨2, by omega⟩ = 0 := by
    rw [OMA.S_mo_481633.transportMap, OMA.S_mo_481633.sphereExp, hg_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnorm_g, hg2_coord]
    rw [hx2_cos]
    have hG' : vFun θ * Real.sinc (rFun θ (vFun θ)) * Real.sin θ -
        Real.cos (rFun θ (vFun θ)) * Real.cos θ = 0 := by
      rw [Real.sinc_of_ne_zero hr_ne]
      simpa [GFun] using hG_zero
    linarith
  have htrans_0 : (1 / 2 : ℝ) ≤ (OMA.S_mo_481633.transportMap d (fGlobal d hd) x) ⟨0, by omega⟩ := by
    rw [OMA.S_mo_481633.transportMap, OMA.S_mo_481633.sphereExp, hg_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcos_gt : (23 / 32 : ℝ) < Real.cos ‖g‖ := by
      have hle_34 : Real.cos (3 / 4 : ℝ) ≤ Real.cos ‖g‖ :=
        Real.strictAntiOn_cos.antitoneOn ⟨norm_nonneg g, by linarith [Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hnorm_g_lt.le
      have hcos_eq : Real.cos (3 / 4 : ℝ) = 1 - 2 * Real.sin (3 / 8 : ℝ) ^ 2 := by
        have := Real.cos_two_mul (3 / 8 : ℝ)
        rw [show 2 * (3 / 8 : ℝ) = 3 / 4 by norm_num] at this
        linarith [Real.sin_sq_add_cos_sq (3 / 8 : ℝ)]
      have hsin38 : Real.sin (3 / 8 : ℝ) < 3 / 8 := Real.sin_lt (by norm_num)
      have hsin38_pos : 0 < Real.sin (3 / 8 : ℝ) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hsin38_sq : Real.sin (3 / 8 : ℝ) ^ 2 < (3 / 8 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hsin38 hsin38_pos.le (by norm_num)
      have : 23 / 32 < Real.cos (3 / 4 : ℝ) := by rw [hcos_eq]; linarith
      linarith
    have hsinc_abs : |Real.sinc ‖g‖| ≤ 1 := by
      by_cases hn0 : ‖g‖ = 0
      · simp [hn0]
      · rw [Real.sinc_of_ne_zero hn0, abs_div, div_le_one (abs_pos.mpr hn0)]
        exact Real.abs_sin_le_abs
    have hprod2 : -(1 / 100 : ℝ) ≤ Real.sinc ‖g‖ * g ⟨0, by omega⟩ := by
      have : |Real.sinc ‖g‖ * g ⟨0, by omega⟩| ≤ 1 / 100 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul hsinc_abs hg0_abs.le (abs_nonneg _) zero_le_one) (by norm_num)
      linarith [(abs_le.mp this).1]
    have hprod1 : (23 / 32 : ℝ) * (99 / 100) ≤ Real.cos ‖g‖ * x ⟨0, by omega⟩ :=
      mul_le_mul hcos_gt.le hx0_gt99.le (by norm_num) (by linarith only [hcos_gt])
    linarith only [hprod1, hprod2]
  exact ⟨htrans_sph, htrans_2, htrans_0⟩

lemma goodSet_hausdorff_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) (goodSet d hd) := by
  let a : ℝ := (deltaVal d hd / 30) / (2 * d)
  have ha_pos : 0 < a := by
    have := deltaVal_pos d hd
    positivity
  let Q : Set (Fin (d - 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-a) a)
  have hQ_pos : 0 < Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) Q :=
    hausdorff_pi_box_pos (d - 1) a ha_pos
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → (Fin (d - 1) → ℝ) := fun y => y.ofLp
  let φ : EuclideanSpace ℝ (Fin d) → (Fin (d - 1) → ℝ) := fun x => ψ (projF d hd x)
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff (dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    have h1 := PiLp.norm_apply_le (x - y) ⟨i.val + 1, by omega⟩
    rw [Real.norm_eq_abs] at h1
    change |(projF d hd x) i - (projF d hd y) i| ≤ dist x y
    rw [projF_apply, projF_apply, dist_eq_norm]
    exact h1
  have hQ_sub : Q ⊆ φ '' goodSet d hd := by
    intro z hz
    let y : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 z
    have hy_norm : ‖y‖ < deltaVal d hd / 30 := by
      have hsq : ‖y‖ ^ 2 < (deltaVal d hd / 30) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle : (∑ i : Fin (d - 1), ‖y i‖ ^ 2) ≤ (d - 1 : ℝ) * a ^ 2 := by
          have hterm : ∀ i : Fin (d - 1), ‖y i‖ ^ 2 ≤ a ^ 2 := fun i => by
            have hzi := hz i (Set.mem_univ i)
            have habs : |z i| ≤ a := abs_le.mpr ⟨hzi.1, hzi.2⟩
            have hyi : ‖y i‖ ^ 2 = (z i) ^ 2 := by simp [y, Real.norm_eq_abs, sq_abs]
            rw [hyi]
            nlinarith [abs_le.mp habs]
          calc (∑ i : Fin (d - 1), ‖y i‖ ^ 2)
              ≤ ∑ _ : Fin (d - 1), a ^ 2 := Finset.sum_le_sum fun i _ => hterm i
            _ = (d - 1 : ℝ) * a ^ 2 := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ d)]
        have hlt : (d - 1 : ℝ) * a ^ 2 < (deltaVal d hd / 30) ^ 2 := by
          have hd_pos : (0 : ℝ) < d := by positivity
          have ha_eq : a * (2 * d) = deltaVal d hd / 30 := div_mul_cancel₀ _ (by positivity)
          have hd_sq : (d - 1 : ℝ) < (2 * (d : ℝ)) ^ 2 := by
            have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
            nlinarith
          calc (d - 1 : ℝ) * a ^ 2 < (2 * (d : ℝ)) ^ 2 * a ^ 2 :=
                mul_lt_mul_of_pos_right hd_sq (sq_pos_of_pos ha_pos)
            _ = (deltaVal d hd / 30) ^ 2 := by
                rw [← mul_pow, mul_comm (2 * (d : ℝ)) a, ha_eq]
        linarith
      nlinarith [norm_nonneg y, deltaVal_pos d hd]
    have hy_lt1 : ‖y‖ < 1 := by linarith [deltaVal_le d hd]
    have hx0_pos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d =>
      if h0 : i.val = 0 then Real.sqrt (1 - ‖y‖ ^ 2) else z ⟨i.val - 1, by omega⟩
    have hx_proj : projF d hd x = y := by
      ext i
      rw [projF_apply]
      simp [x, y]
    have hx_mem : x ∈ goodSet d hd := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        have hsq1 : ‖x‖ ^ 2 = 1 := by
          rw [norm_sq_eq_x0_sq_add_projF d hd x, hx_proj]
          have hx0_eq : x ⟨0, by omega⟩ = Real.sqrt (1 - ‖y‖ ^ 2) := by simp [x]
          rw [hx0_eq, Real.sq_sqrt (by nlinarith [norm_nonneg y])]
          ring
        nlinarith [norm_nonneg x]
      · simp [x, hx0_pos]
      · rwa [hx_proj]
    refine ⟨x, hx_mem, ?_⟩
    ext i
    simp [φ, ψ, hx_proj, y]
  have hle := hφ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (goodSet d hd)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact lt_of_lt_of_le (lt_of_lt_of_le hQ_pos (measure_mono hQ_sub)) hle

lemma equator_hausdorff_zero (d : ℕ) (hd : 3 ≤ d) :
    Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
      (OMA.S_mo_481633.transportMap d (fGlobal d hd) '' goodSet d hd) = 0 := by
  let K : Set (Fin (d - 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK0 : Measure.hausdorffMeasure ((d - 2 + 1 : ℕ) : ℝ) K = 0 :=
    hausdorff_cube_zero (d - 2)
  have hd_eq : d - 2 + 1 = d - 1 := by omega
  rw [hd_eq] at hK0
  let sumSq : (Fin (d - 2) → ℝ) → ℝ := fun w => ∑ k : Fin (d - 2), (w k) ^ 2
  let chart : (Fin (d - 2) → ℝ) → EuclideanSpace ℝ (Fin d) := fun w =>
    WithLp.toLp 2 fun i : Fin d =>
      if h0 : i.val = 0 then Real.sqrt (max (1 / 16 : ℝ) (1 - sumSq w))
      else if h1 : i.val = 1 then w ⟨0, by omega⟩
      else if h2 : i.val = 2 then 0
      else w ⟨i.val - 2, by omega⟩
  let L : NNReal := ⟨5 * d, by positivity⟩
  have hLip : LipschitzOnWith L chart K := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => ?_
    rw [dist_eq_norm]
    have hsum_diff : |sumSq w₁ - sumSq w₂| ≤ 2 * (d : ℝ) * dist w₁ w₂ := by
      have hterm : ∀ k : Fin (d - 2), |(w₁ k) ^ 2 - (w₂ k) ^ 2| ≤ 2 * dist w₁ w₂ := fun k => by
        have hk1 : |w₁ k| ≤ 1 := abs_le.mpr (hw₁ k (Set.mem_univ k))
        have hk2 : |w₂ k| ≤ 1 := abs_le.mpr (hw₂ k (Set.mem_univ k))
        have hd_k : |w₁ k - w₂ k| ≤ dist w₁ w₂ := by
          simpa [Real.dist_eq] using dist_le_pi_dist w₁ w₂ k
        rw [show (w₁ k) ^ 2 - (w₂ k) ^ 2 = (w₁ k + w₂ k) * (w₁ k - w₂ k) by ring, abs_mul]
        have hadd : |w₁ k + w₂ k| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
        exact mul_le_mul hadd hd_k (abs_nonneg _) (by norm_num)
      calc |sumSq w₁ - sumSq w₂|
          = |∑ k : Fin (d - 2), ((w₁ k) ^ 2 - (w₂ k) ^ 2)| := by simp [sumSq, Finset.sum_sub_distrib]
        _ ≤ ∑ k : Fin (d - 2), |(w₁ k) ^ 2 - (w₂ k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (d - 2), (2 * dist w₁ w₂) := Finset.sum_le_sum fun k _ => hterm k
        _ = (d - 2 : ℕ) * (2 * dist w₁ w₂) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 2 * (d : ℝ) * dist w₁ w₂ := by
            have hle : ((d - 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.sub_le d 2)
            nlinarith [dist_nonneg (x := w₁) (y := w₂)]
    have hcoord0 : |chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩| ≤
        2 * |sumSq w₁ - sumSq w₂| := by
      simp only [chart, ↓reduceDIte]
      set a₁ := max (1 / 16 : ℝ) (1 - sumSq w₁)
      set a₂ := max (1 / 16 : ℝ) (1 - sumSq w₂)
      have ha1 : (1 / 16 : ℝ) ≤ a₁ := le_max_left _ _
      have ha2 : (1 / 16 : ℝ) ≤ a₂ := le_max_left _ _
      have hs1 : (1 / 4 : ℝ) ≤ Real.sqrt a₁ := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
      have hs2 : (1 / 4 : ℝ) ≤ Real.sqrt a₂ := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
      have hdiff_sq : (Real.sqrt a₁ - Real.sqrt a₂) * (Real.sqrt a₁ + Real.sqrt a₂) = a₁ - a₂ := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a₁), Real.sq_sqrt (by linarith : 0 ≤ a₂)]
      have hden_ge : (1 / 2 : ℝ) ≤ Real.sqrt a₁ + Real.sqrt a₂ := by linarith
      have habs_sq : |Real.sqrt a₁ - Real.sqrt a₂| ≤ 2 * |a₁ - a₂| := by
        have : |Real.sqrt a₁ - Real.sqrt a₂| * (1 / 2 : ℝ) ≤
            |Real.sqrt a₁ - Real.sqrt a₂| * (Real.sqrt a₁ + Real.sqrt a₂) :=
          mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
        rw [← abs_of_pos (by linarith : 0 < Real.sqrt a₁ + Real.sqrt a₂), ← abs_mul, hdiff_sq] at this
        linarith
      have hmax : |a₁ - a₂| ≤ |(1 - sumSq w₁) - (1 - sumSq w₂)| := by
        dsimp [a₁, a₂]
        by_cases h1 : (1 / 16 : ℝ) ≤ 1 - sumSq w₁ <;> by_cases h2 : (1 / 16 : ℝ) ≤ 1 - sumSq w₂
        · rw [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left (by linarith), abs_le]
          constructor <;> linarith [neg_abs_le ((1 - sumSq w₁) - (1 - sumSq w₂)),
            le_abs_self ((1 - sumSq w₁) - (1 - sumSq w₂))]
        · rw [max_eq_left (by linarith), max_eq_right h2, abs_le]
          constructor <;> linarith [neg_abs_le ((1 - sumSq w₁) - (1 - sumSq w₂)),
            le_abs_self ((1 - sumSq w₁) - (1 - sumSq w₂))]
        · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          simp
      have heq_sub : |(1 - sumSq w₁) - (1 - sumSq w₂)| = |sumSq w₁ - sumSq w₂| := by
        rw [show (1 - sumSq w₁) - (1 - sumSq w₂) = -(sumSq w₁ - sumSq w₂) by ring, abs_neg]
      linarith
    have hle_sum : ‖chart w₁ - chart w₂‖ ^ 2 ≤ ((5 * (d : ℝ)) * dist w₁ w₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0' : (chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩) ^ 2 ≤
          (4 * (d : ℝ) * dist w₁ w₂) ^ 2 := by
        have habs : |chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩| ≤ 4 * (d : ℝ) * dist w₁ w₂ := by
          linarith
        rw [← sq_abs (chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hrest : ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
          (chart w₁ i - chart w₂ i) ^ 2 ≤ dist w₁ w₂ ^ 2 := by
        intro i hi
        have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        by_cases h1 : i.val = 1
        · have hd0 : |w₁ ⟨0, by omega⟩ - w₂ ⟨0, by omega⟩| ≤ dist w₁ w₂ := by
            simpa [Real.dist_eq] using dist_le_pi_dist w₁ w₂ ⟨0, by omega⟩
          have hc : |chart w₁ i - chart w₂ i| ≤ dist w₁ w₂ := by simpa [chart, h0, h1] using hd0
          rw [← sq_abs (chart w₁ i - chart w₂ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        · by_cases h2 : i.val = 2
          · simp [chart, h2]
          · have hdk : |w₁ ⟨i.val - 2, by omega⟩ - w₂ ⟨i.val - 2, by omega⟩| ≤ dist w₁ w₂ := by
              simpa [Real.dist_eq] using dist_le_pi_dist w₁ w₂ ⟨i.val - 2, by omega⟩
            have hc : |chart w₁ i - chart w₂ i| ≤ dist w₁ w₂ := by simpa [chart, h0, h1, h2] using hdk
            rw [← sq_abs (chart w₁ i - chart w₂ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      have heq_s : (∑ i : Fin d, ‖(chart w₁ - chart w₂) i‖ ^ 2) =
          (chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩) ^ 2 +
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (chart w₁ i - chart w₂ i) ^ 2 := by
        have h1 : (∑ i : Fin d, ‖(chart w₁ - chart w₂) i‖ ^ 2) =
            ∑ i : Fin d, (chart w₁ i - chart w₂ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
        rw [h1, ← Finset.add_sum_erase Finset.univ (fun i => (chart w₁ i - chart w₂ i) ^ 2)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      rw [heq_s]
      have hsum_r : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (chart w₁ i - chart w₂ i) ^ 2 ≤
          (d : ℝ) * dist w₁ w₂ ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (chart w₁ i - chart w₂ i) ^ 2
            ≤ ∑ _ ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), dist w₁ w₂ ^ 2 :=
              Finset.sum_le_sum fun i hi => hrest i (Finset.ne_of_mem_erase hi)
          _ = ((Finset.univ.erase (⟨0, by omega⟩ : Fin d)).card : ℝ) * dist w₁ w₂ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * dist w₁ w₂ ^ 2 := by
              have hc : (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).card ≤ d := by
                simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_erase_le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have h16 : (16 * (d : ℝ) ^ 2 + d) * dist w₁ w₂ ^ 2 ≤ 25 * (d : ℝ) ^ 2 * dist w₁ w₂ ^ 2 := by
        nlinarith [sq_nonneg (dist w₁ w₂)]
      calc (chart w₁ ⟨0, by omega⟩ - chart w₂ ⟨0, by omega⟩) ^ 2 +
              ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (chart w₁ i - chart w₂ i) ^ 2
          ≤ (4 * (d : ℝ) * dist w₁ w₂) ^ 2 + (d : ℝ) * dist w₁ w₂ ^ 2 := add_le_add h0' hsum_r
        _ = (16 * (d : ℝ) ^ 2 + d) * dist w₁ w₂ ^ 2 := by ring
        _ ≤ 25 * (d : ℝ) ^ 2 * dist w₁ w₂ ^ 2 := h16
        _ = ((5 * (d : ℝ)) * dist w₁ w₂) ^ 2 := by ring
    have hL_coe : (L : ℝ) = 5 * (d : ℝ) := rfl
    rw [hL_coe]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle_sum
  have himg_sub : OMA.S_mo_481633.transportMap d (fGlobal d hd) '' goodSet d hd ⊆ chart '' K := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨hy_sph, hy2, hy0⟩ := goodSet_transportMap_props d hd hx
    set z := OMA.S_mo_481633.transportMap d (fGlobal d hd) x
    have hnz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
    let w : Fin (d - 2) → ℝ := fun k => if k.val = 0 then z ⟨1, by omega⟩ else z ⟨k.val + 2, by omega⟩
    have hw_mem : w ∈ K := by
      intro k _
      by_cases hk : k.val = 0
      · have hle : |z ⟨1, by omega⟩| ≤ 1 := by
          simpa [Real.norm_eq_abs, hnz] using PiLp.norm_apply_le z ⟨1, by omega⟩
        simpa [w, hk] using abs_le.mp hle
      · have hle : |z ⟨k.val + 2, by omega⟩| ≤ 1 := by
          simpa [Real.norm_eq_abs, hnz] using PiLp.norm_apply_le z ⟨k.val + 2, by omega⟩
        simpa [w, hk] using abs_le.mp hle
    have hsum_eq : sumSq w + (z ⟨0, by omega⟩) ^ 2 + (z ⟨2, by omega⟩) ^ 2 = 1 := by
      have hz_sq : ∑ i : Fin d, z i ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq z
        rw [hnz, one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1.symm
      have he1 : (∑ i : Fin d, z i ^ 2) =
          ∑ i : Fin (((d - 3) + 1) + 1 + 1),
            z (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d) i) ^ 2 :=
        (Equiv.sum_comp (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d))
          (fun i : Fin d => z i ^ 2)).symm
      have he2 : sumSq w =
          ∑ k : Fin ((d - 3) + 1),
            (w (finCongr (by omega : (d - 3) + 1 = d - 2) k)) ^ 2 :=
        (Equiv.sum_comp (finCongr (by omega : (d - 3) + 1 = d - 2))
          (fun k : Fin (d - 2) => (w k) ^ 2)).symm
      rw [he2, Fin.sum_univ_succ]
      rw [he1, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hz_sq
      have hw0 : w (finCongr (by omega : (d - 3) + 1 = d - 2) 0) = z ⟨1, by omega⟩ := by
        simp [w]
      have hw_tail : ∀ k : Fin (d - 3),
          (w (finCongr (by omega : (d - 3) + 1 = d - 2) k.succ)) ^ 2 =
            (z (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d) k.succ.succ.succ)) ^ 2 := by
        intro k
        have hne : (finCongr (by omega : (d - 3) + 1 = d - 2) k.succ).val ≠ 0 := by simp
        simp [w, hne, Fin.succ]
      have hsum_tail :
          (∑ k : Fin (d - 3), (w (finCongr (by omega : (d - 3) + 1 = d - 2) k.succ)) ^ 2) =
          ∑ k : Fin (d - 3),
            (z (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d) k.succ.succ.succ)) ^ 2 :=
        Finset.sum_congr rfl fun k _ => hw_tail k
      rw [hw0, hsum_tail]
      have hc0 : (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d) 0) = ⟨0, by omega⟩ := Fin.ext rfl
      have hc1 : (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d) (0 : Fin (((d - 3) + 1) + 1)).succ) =
          ⟨1, by omega⟩ := Fin.ext rfl
      have hc2 : (finCongr (by omega : ((d - 3) + 1) + 1 + 1 = d)
          (0 : Fin ((d - 3) + 1)).succ.succ) = ⟨2, by omega⟩ := Fin.ext rfl
      rw [hc0, hc1, hc2] at hz_sq
      linarith
    have hchart_eq : chart w = z := by
      ext i
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        simp only [chart, ↓reduceDIte]
        have h1ms : 1 - sumSq w = (z ⟨0, by omega⟩) ^ 2 := by rw [hy2] at hsum_eq; linarith
        have hge16 : (1 / 16 : ℝ) ≤ (z ⟨0, by omega⟩) ^ 2 := by nlinarith
        rw [h1ms, max_eq_right hge16, Real.sqrt_sq (by linarith)]
      · by_cases h1 : i.val = 1
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi1]
          simp [chart, w]
        · by_cases h2 : i.val = 2
          · have hi2 : i = ⟨2, by omega⟩ := Fin.ext h2
            rw [hi2, hy2]
            simp [chart]
          · have hk_ne : (⟨i.val - 2, by omega⟩ : Fin (d - 2)).val ≠ 0 := by dsimp; omega
            simp only [chart, h0, ↓reduceDIte, h1, h2, w, hk_ne]
            have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
            rw [hi_eq]
            simp
    exact ⟨w, hw_mem, hchart_eq⟩
  have himg_le := hLip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1))
  rw [hK0, mul_zero] at himg_le
  have hzero : Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) (chart '' K) = 0 := by
    simpa [le_zero_iff] using himg_le
  simpa [le_zero_iff] using (measure_mono himg_sub).trans hzero.le

end LocalGeometry

theorem OMA.solution : type_of% @OMA.S_mo_481633.main := by
  intro d hd
  refine ⟨fGlobal d hd, goodSet d hd, fGlobal_contDiff d hd, ?_, ?_, ?_, ?_⟩
  · intro x hx v hxv hv0
    exact onePlusHessianQuad_pos d hd hx hxv hv0
  · exact fun x hx => hx.1
  · rw [show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
    exact goodSet_hausdorff_pos d hd
  · rw [show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
    exact equator_hausdorff_zero d hd
