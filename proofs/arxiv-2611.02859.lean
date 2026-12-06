import OMAStatements.S_arxiv_2611_02859
import Mathlib

/-!
# The time-change ODE has only the zero solution when s ≥ 1/2 (arXiv:2611.02859)

Sets `t₀ = sSup {u ∈ [0, t] | ∀ r ∈ [0, u], S r = 0}` and rules out `t₀ < t`.
In the linear bound case `g v ≤ M v`, maximizes `S` over a short interval `[t₀, t₀ + δ]`
with `δ < 1 / (2 M')` to get `K ≤ K / 2`. In the log-linear Osgood case
`g v ≤ C v log(1 / v)`, shifts by `η > 0`, compares via monotonicity of `u ↦ u log(1 / u)`
on `(0, e⁻²]`, and applies the mean value theorem to `-log(log(1 / (S r + η))) - C' r`
to obtain a contradiction as `η → 0⁺`.
-/

open Set MeasureTheory Filter Topology

private lemma mul_log_inv_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ Real.exp (-2)) :
    u * Real.log (1 / u) ≤ v * Real.log (1 / v) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  let f : ℝ → ℝ := fun x => x * Real.log (1 / x)
  have hderiv : ∀ x ∈ Ioo u v, HasDerivAt f (Real.log (1 / x) - 1) x := by
    intro x hx
    have hx_pos : 0 < x := hu.trans hx.1
    have h1 : HasDerivAt (fun y => 1 / y) (-(x ^ 2)⁻¹) x := by
      simpa only [one_div] using hasDerivAt_inv hx_pos.ne'
    have h2 : HasDerivAt (fun y => Real.log (1 / y)) ((-(x ^ 2)⁻¹) / (1 / x)) x :=
      h1.log (div_pos one_pos hx_pos).ne'
    have h3 : HasDerivAt f (1 * Real.log (1 / x) + x * ((-(x ^ 2)⁻¹) / (1 / x))) x :=
      (hasDerivAt_id x).mul h2
    refine h3.congr_deriv ?_
    field_simp [hx_pos.ne']
    ring
  have hcont : ContinuousOn f (Icc u v) := by
    refine continuousOn_id.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id ?_) ?_)
    · intro x hx; exact (hu.trans_le hx.1).ne'
    · intro x hx; exact (div_pos one_pos (hu.trans_le hx.1)).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont fun x hx => hderiv x hx
  have hc_pos : 0 < c := hu.trans hc.1
  have hc_le : c ≤ Real.exp (-2) := hc.2.le.trans hv
  have hinv_ge : Real.exp 2 ≤ 1 / c := by
    rw [le_div_iff₀ hc_pos]
    calc Real.exp 2 * c ≤ Real.exp 2 * Real.exp (-2) :=
          mul_le_mul_of_nonneg_left hc_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hlog_ge : 2 ≤ Real.log (1 / c) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (1 / c) := Real.log_le_log (Real.exp_pos 2) hinv_ge
  have hpos_slope : 0 ≤ (f v - f u) / (v - u) := by rw [← hslope]; linarith
  have hvu : 0 < v - u := sub_pos.mpr hlt
  have : 0 ≤ f v - f u := by
    calc 0 ≤ (v - u) * ((f v - f u) / (v - u)) := mul_nonneg hvu.le hpos_slope
      _ = f v - f u := mul_div_cancel₀ _ hvu.ne'
  linarith

private lemma mul_log_inv_small (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v ≤ Real.exp (-2) ∧ v * Real.log (1 / v) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (4 / ε))
  have hN4 : (4 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNε : 4 / ε < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := by linarith
  refine ⟨Real.exp (-(N : ℝ)), Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hexp : ((N : ℝ) / 2) + 1 ≤ Real.exp ((N : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((N : ℝ) / 2)]
  have hexp2 : (N : ℝ) ^ 2 / 4 ≤ Real.exp (N : ℝ) := by
    have h1 : (N : ℝ) / 2 ≤ Real.exp ((N : ℝ) / 2) := by linarith
    have h2 := mul_self_le_mul_self (by positivity) h1
    rw [← Real.exp_add, show (N : ℝ) / 2 + (N : ℝ) / 2 = N by ring] at h2
    linarith
  have hmul : Real.exp (-(N : ℝ)) * N = N / Real.exp N := by
    rw [Real.exp_neg, inv_mul_eq_div]
  rw [hmul, div_lt_iff₀ (Real.exp_pos _)]
  have hlt : (N : ℝ) < ε * ((N : ℝ) ^ 2 / 4) := by
    rw [div_lt_iff₀ hε] at hNε
    have h1 : 4 < ε * N := by linarith
    nlinarith
  have he2 : ε * ((N : ℝ) ^ 2 / 4) ≤ ε * Real.exp N :=
    mul_le_mul_of_nonneg_left hexp2 hε.le
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hbound hS hS0 hInt t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hInt 0 le_rfl, intervalIntegral.integral_same]
  by_contra hSt_ne
  have hSt_pos : 0 < S t := lt_of_le_of_ne (hS0 t ht) (Ne.symm hSt_ne)
  have hS_zero : S 0 = 0 := by rw [hInt 0 le_rfl, intervalIntegral.integral_same]
  have hgS_cont : ContinuousOn (fun r => g (S r)) (Icc 0 t) :=
    hg.comp (hS.mono Icc_subset_Ici_self) fun r hr => hS0 r hr.1
  let A : Set ℝ := {u ∈ Icc 0 t | ∀ r ∈ Icc 0 u, S r = 0}
  have h0A : 0 ∈ A := ⟨⟨le_rfl, ht_pos.le⟩, fun r hr => by
    have : r = 0 := le_antisymm hr.2 hr.1
    rw [this, hS_zero]⟩
  have hA_bdd : BddAbove A := ⟨t, fun u hu => hu.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_Icc : t₀ ∈ Icc 0 t := ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun u hu => hu.1.2⟩
  have hzero_lt : ∀ r, 0 ≤ r → r < t₀ → S r = 0 := by
    intro r hr0 hrt₀
    obtain ⟨u, huA, hru⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hrt₀
    exact huA.2 r ⟨hr0, hru.le⟩
  have hSt₀ : S t₀ = 0 := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with ht₀0 | ht₀_pos
    · rw [← ht₀0, hS_zero]
    · by_contra hne
      have hpos_val : 0 < |S t₀| := abs_pos.mpr hne
      obtain ⟨δ, hδ, hδ_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hS t₀ ht₀_Icc.1) (|S t₀| / 2) (half_pos hpos_val)
      let r := max 0 (t₀ - δ / 2)
      have hr_lt : r < t₀ := max_lt ht₀_pos (by linarith)
      have hr0 : 0 ≤ r := le_max_left _ _
      have hr_dist : dist r t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr_lt.le)]
        have : t₀ - δ / 2 ≤ r := le_max_right _ _
        linarith
      have hSr : S r = 0 := hzero_lt r hr0 hr_lt
      have hball := hδ_ball hr0 hr_dist
      rw [Real.dist_eq, hSr, zero_sub, abs_neg] at hball
      linarith
  have ht₀_mem : t₀ ∈ A := ⟨ht₀_Icc, fun r hr => by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hSt₀
    · exact hzero_lt r hr.1 hlt⟩
  have ht₀_lt_t : t₀ < t := by
    refine lt_of_le_of_ne ht₀_Icc.2 ?_
    intro heq
    rw [heq] at hSt₀
    linarith
  have hS_diff : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t →
      S v - S u = ∫ r in u..v, g (S r) := by
    intro u v hu huv hv
    have hu_int : IntervalIntegrable (fun r => g (S r)) volume 0 u :=
      (hgS_cont.mono (Icc_subset_Icc_right (huv.trans hv))).intervalIntegrable_of_Icc hu
    have huv_int : IntervalIntegrable (fun r => g (S r)) volume u v :=
      (hgS_cont.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
    have hv_int : S v = ∫ r in (0 : ℝ)..v, g (S r) := hInt v (hu.trans huv)
    have hu_int_eq : S u = ∫ r in (0 : ℝ)..u, g (S r) := hInt u hu
    rw [hv_int, hu_int_eq, ← intervalIntegral.integral_add_adjacent_intervals hu_int huv_int]
    ring
  rcases hbound with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
  · let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM' : ∀ v, 0 ≤ v → g v ≤ M' * v := fun v hv =>
      (hM v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)
    let δ : ℝ := min (t - t₀) (1 / (2 * M'))
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht₀_lt_t) (by positivity)
    have hδ_le : t₀ + δ ≤ t := by have := min_le_left (t - t₀) (1 / (2 * M')); linarith
    have hS_Icc : ContinuousOn S (Icc t₀ (t₀ + δ)) :=
      hS.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_Icc.1))
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, by linarith⟩⟩ hS_Icc
    let K : ℝ := S r₀
    have hK_pos : 0 < K := by
      by_contra hK_nonpos
      have hK_zero : K ≤ 0 := not_lt.mp hK_nonpos
      have hall : ∀ r ∈ Icc 0 (t₀ + δ), S r = 0 := by
        intro r hr
        rcases le_or_gt r t₀ with hrt₀ | hrt₀
        · exact ht₀_mem.2 r ⟨hr.1, hrt₀⟩
        · have hle : S r ≤ K := hr₀_max ⟨hrt₀.le, hr.2⟩
          exact le_antisymm (hle.trans hK_zero) (hS0 r hr.1)
      have hmem : t₀ + δ ∈ A := ⟨⟨by linarith [ht₀_Icc.1], hδ_le⟩, hall⟩
      linarith [le_csSup hA_bdd hmem]
    have hr₀_ge : 0 ≤ r₀ := ht₀_Icc.1.trans hr₀_mem.1
    have hr₀_le : r₀ ≤ t := hr₀_mem.2.trans hδ_le
    have hdiff := hS_diff t₀ r₀ ht₀_Icc.1 hr₀_mem.1 hr₀_le
    rw [hSt₀, sub_zero] at hdiff
    have hint_g : IntervalIntegrable (fun r => g (S r)) volume t₀ r₀ :=
      (hgS_cont.mono (Icc_subset_Icc ht₀_Icc.1 hr₀_le)).intervalIntegrable_of_Icc hr₀_mem.1
    have hle_int : ∫ r in t₀..r₀, g (S r) ≤ ∫ _ in t₀..r₀, (M' * K) := by
      refine intervalIntegral.integral_mono_on hr₀_mem.1 hint_g intervalIntegrable_const ?_
      intro r hr
      have hr0 : 0 ≤ r := ht₀_Icc.1.trans hr.1
      have hr_le : S r ≤ K := hr₀_max ⟨hr.1, hr.2.trans hr₀_mem.2⟩
      exact (hM' (S r) (hS0 r hr0)).trans (mul_le_mul_of_nonneg_left hr_le hM'_pos.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
    have hgap : r₀ - t₀ ≤ 1 / (2 * M') := by
      have := min_le_right (t - t₀) (1 / (2 * M'))
      linarith [hr₀_mem.2]
    have hbound_K : K ≤ (r₀ - t₀) * (M' * K) := le_trans (le_of_eq hdiff) hle_int
    have hhalf : (r₀ - t₀) * (M' * K) ≤ (1 / (2 * M')) * (M' * K) :=
      mul_le_mul_of_nonneg_right hgap (by positivity)
    have hsimp : (1 / (2 * M')) * (M' * K) = K / 2 := by
      field_simp [hM'_pos.ne']
    linarith
  · let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let B : ℝ := min v₀ (Real.exp (-2))
    have hB_pos : 0 < B := lt_min hv₀ (Real.exp_pos _)
    have hB_le_v₀ : B ≤ v₀ := min_le_left _ _
    have hB_le_exp : B ≤ Real.exp (-2) := min_le_right _ _
    have hle1 : Real.exp (-2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    have hg0_le : g 0 ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δg, hδg, hδg_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hg 0 (Set.mem_Ici.mpr le_rfl)) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (max (4 / (ε / (2 * C'))) (Real.log (1 / min B (δg / 2)) + 1)))
      have hN4 : (4 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
      have hNε : 4 / (ε / (2 * C')) < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hNB : Real.log (1 / min B (δg / 2)) + 1 < N :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      let v₁ : ℝ := Real.exp (-(N : ℝ))
      have hv₁_pos : 0 < v₁ := Real.exp_pos _
      have hv₁_le_min : v₁ ≤ min B (δg / 2) := by
        have h1 : Real.exp (-(Real.log (1 / min B (δg / 2)))) = min B (δg / 2) := by
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos (lt_min hB_pos (half_pos hδg))), one_div, inv_inv]
        calc v₁ ≤ Real.exp (-(Real.log (1 / min B (δg / 2)))) := Real.exp_le_exp.mpr (by linarith)
          _ = min B (δg / 2) := h1
      have hv₁_le_B : v₁ ≤ B := hv₁_le_min.trans (min_le_left _ _)
      have hv₁_lt_δ : dist v₁ 0 < δg := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hv₁_pos]
        exact lt_of_le_of_lt (hv₁_le_min.trans (min_le_right _ _)) (half_lt_self hδg)
      have hgv₁ : g v₁ ≤ C' * v₁ * Real.log (1 / v₁) := by
        have h1 := hC v₁ hv₁_pos (hv₁_le_B.trans hB_le_v₀)
        have hv₁_exp : v₁ ≤ Real.exp (-2) := hv₁_le_B.trans hB_le_exp
        have hlog1 : 0 ≤ Real.log (1 / v₁) :=
          Real.log_nonneg ((one_le_div hv₁_pos).mpr (hv₁_exp.trans hle1))
        have hprod_nn : 0 ≤ v₁ * Real.log (1 / v₁) := mul_nonneg hv₁_pos.le hlog1
        nlinarith [le_max_left C 1]
      have hv₁_small : C' * (v₁ * Real.log (1 / v₁)) < ε / 2 := by
        have hexp : ((N : ℝ) / 2) + 1 ≤ Real.exp ((N : ℝ) / 2) := by
          linarith [Real.add_one_le_exp ((N : ℝ) / 2)]
        have hexp2 : (N : ℝ) ^ 2 / 4 ≤ Real.exp (N : ℝ) := by
          have h1 : (N : ℝ) / 2 ≤ Real.exp ((N : ℝ) / 2) := by linarith
          have h2 := mul_self_le_mul_self (by positivity) h1
          rw [← Real.exp_add, show (N : ℝ) / 2 + (N : ℝ) / 2 = N by ring] at h2
          linarith
        have hlogv : Real.log (1 / v₁) = N := by
          dsimp [v₁]
          rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
        rw [hlogv]
        have hmul : v₁ * N = N / Real.exp N := by
          dsimp [v₁]
          rw [Real.exp_neg, inv_mul_eq_div]
        rw [hmul, mul_div_assoc', div_lt_iff₀ (Real.exp_pos _)]
        have hdiv : 4 < N * (ε / (2 * C')) := (div_lt_iff₀ (by positivity)).mp hNε
        have h8 : 8 * C' < ε * N := by
          have hmul2 : 4 * (2 * C') < (N * (ε / (2 * C'))) * (2 * C') :=
            mul_lt_mul_of_pos_right hdiv (by positivity)
          have heq : (N * (ε / (2 * C'))) * (2 * C') = ε * N := by
            field_simp [hC'_pos.ne']
          linarith
        have h1 : C' * N < (ε / 2) * ((N : ℝ) ^ 2 / 4) := by
          have hN_nn : (0 : ℝ) ≤ N := by positivity
          have hmulN : 8 * C' * N < (ε * N) * N := mul_lt_mul_of_pos_right h8 (by linarith)
          linarith
        have h2 : (ε / 2) * ((N : ℝ) ^ 2 / 4) ≤ (ε / 2) * Real.exp N :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
        linarith
      have hball := hδg_ball hv₁_pos.le hv₁_lt_δ
      rw [Real.dist_eq] at hball
      linarith [le_abs_self (g 0 - g v₁), abs_sub_comm (g v₁) (g 0)]
    obtain ⟨δ, hδ, hδ_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hS t₀ ht₀_Icc.1) (B / 2) (half_pos hB_pos)
    let δ' : ℝ := min (t - t₀) (δ / 2)
    have hδ'_pos : 0 < δ' := lt_min (sub_pos.mpr ht₀_lt_t) (half_pos hδ)
    have hS_small : ∀ r ∈ Icc t₀ (t₀ + δ'), S r < B / 2 := by
      intro r hr
      have hr0 : 0 ≤ r := ht₀_Icc.1.trans hr.1
      have hdist : dist r t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hr.2)
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      have hball := hδ_ball hr0 hdist
      rw [Real.dist_eq, hSt₀, sub_zero] at hball
      linarith [le_abs_self (S r)]
    have hex_pos : ∃ r₁ ∈ Ioc t₀ (t₀ + δ'), 0 < S r₁ := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ r ∈ Icc 0 (t₀ + δ'), S r = 0 := by
        intro r hr
        rcases le_or_gt r t₀ with hrt₀ | hrt₀
        · exact ht₀_mem.2 r ⟨hr.1, hrt₀⟩
        · exact le_antisymm (hnone r ⟨hrt₀, hr.2⟩) (hS0 r hr.1)
      have hmem : t₀ + δ' ∈ A :=
        ⟨⟨by linarith [ht₀_Icc.1], by linarith [min_le_left (t - t₀) (δ / 2)]⟩, hall⟩
      linarith [le_csSup hA_bdd hmem]
    obtain ⟨r₁, hr₁_mem, hSr₁_pos⟩ := hex_pos
    have hr₁_le_t : r₁ ≤ t := hr₁_mem.2.trans (by linarith [min_le_left (t - t₀) (δ / 2)])
    have hSr₁_lt : S r₁ < B / 2 := hS_small r₁ ⟨hr₁_mem.1.le, hr₁_mem.2⟩
    have hSr₁_lt_exp : S r₁ < Real.exp (-2) := by linarith [hB_le_exp]
    have hlog1_r₁ : 2 < Real.log (1 / S r₁) := by
      have hinv : Real.exp 2 < 1 / S r₁ := by
        rw [lt_div_iff₀ hSr₁_pos]
        calc Real.exp 2 * S r₁ < Real.exp 2 * Real.exp (-2) :=
              mul_lt_mul_of_pos_left hSr₁_lt_exp (Real.exp_pos 2)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log (1 / S r₁) := Real.log_lt_log (Real.exp_pos 2) hinv
    let bound : ℝ := C' * (r₁ - t₀) + Real.log (Real.log (1 / S r₁))
    let η : ℝ := min (B / 2) (Real.exp (-Real.exp (max bound 2 + 1)))
    have hη_pos : 0 < η := lt_min (half_pos hB_pos) (Real.exp_pos _)
    have hη_le_B : η ≤ B / 2 := min_le_left _ _
    have hη_le_exp : η ≤ Real.exp (-Real.exp (max bound 2 + 1)) := min_le_right _ _
    have hstep_bound : ∀ r ∈ Icc t₀ r₁,
        0 < S r + η ∧ S r + η ≤ B ∧ g (S r) ≤ C' * (S r + η) * Real.log (1 / (S r + η)) := by
      intro r hr
      have hr0 : 0 ≤ r := ht₀_Icc.1.trans hr.1
      have hSr_nn : 0 ≤ S r := hS0 r hr0
      have hSr_lt : S r < B / 2 := hS_small r ⟨hr.1, hr.2.trans hr₁_mem.2⟩
      refine ⟨by linarith, by linarith, ?_⟩
      have hsum_pos : 0 < S r + η := by linarith
      have hsum_exp : S r + η ≤ Real.exp (-2) := by linarith [hB_le_exp]
      have hinv_ge : Real.exp 2 ≤ 1 / (S r + η) := by
        rw [le_div_iff₀ hsum_pos]
        calc Real.exp 2 * (S r + η) ≤ Real.exp 2 * Real.exp (-2) :=
              mul_le_mul_of_nonneg_left hsum_exp (Real.exp_pos 2).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hlog_ge : 2 ≤ Real.log (1 / (S r + η)) := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (1 / (S r + η)) := Real.log_le_log (Real.exp_pos 2) hinv_ge
      rcases eq_or_lt_of_le hSr_nn with hSr0 | hSr_pos
      · rw [← hSr0] at hlog_ge ⊢
        rw [zero_add] at hlog_ge
        have hpos_rhs : 0 ≤ C' * (0 + η) * Real.log (1 / (0 + η)) := by
          rw [zero_add]
          have : 0 ≤ Real.log (1 / η) := by linarith
          positivity
        linarith
      · have hmono := mul_log_inv_mono hSr_pos (by linarith : S r ≤ S r + η) hsum_exp
        have hSr_le_v₀ : S r ≤ v₀ := by linarith
        have hg_le := hC (S r) hSr_pos hSr_le_v₀
        have hSr_log_nn : 0 ≤ S r * Real.log (1 / S r) := by
          have h1 : S r ≤ Real.exp (-2) := by linarith
          have h2 : 1 ≤ 1 / S r := (one_le_div hSr_pos).mpr (h1.trans hle1)
          exact mul_nonneg hSr_pos.le (Real.log_nonneg h2)
        have hC_le : g (S r) ≤ C' * (S r * Real.log (1 / S r)) := by
          have := mul_le_mul_of_nonneg_right (le_max_left C 1) hSr_log_nn
          linarith
        nlinarith
    let φ : ℝ → ℝ := fun r => -Real.log (Real.log (1 / (S r + η))) - C' * r
    have hlog_pos_Icc : ∀ r ∈ Icc t₀ r₁, 2 ≤ Real.log (1 / (S r + η)) := by
      intro r hr
      have ⟨h1, h2, _⟩ := hstep_bound r hr
      have hinv : Real.exp 2 ≤ 1 / (S r + η) := by
        rw [le_div_iff₀ h1]
        calc Real.exp 2 * (S r + η) ≤ Real.exp 2 * Real.exp (-2) :=
              mul_le_mul_of_nonneg_left (h2.trans hB_le_exp) (Real.exp_pos 2).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (1 / (S r + η)) := Real.log_le_log (Real.exp_pos 2) hinv
    have hφ_cont : ContinuousOn φ (Icc t₀ r₁) := by
      have hS_sub : ContinuousOn S (Icc t₀ r₁) :=
        hS.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_Icc.1))
      have h1 : ContinuousOn (fun r => 1 / (S r + η)) (Icc t₀ r₁) :=
        continuousOn_const.div (hS_sub.add continuousOn_const) fun r hr =>
          (hstep_bound r hr).1.ne'
      have h2 : ContinuousOn (fun r => Real.log (1 / (S r + η))) (Icc t₀ r₁) :=
        h1.log fun r hr => (div_pos one_pos (hstep_bound r hr).1).ne'
      have h3 : ContinuousOn (fun r => -Real.log (Real.log (1 / (S r + η)))) (Icc t₀ r₁) :=
        (h2.log fun r hr => by linarith [hlog_pos_Icc r hr]).neg
      exact h3.sub (continuousOn_const.mul continuousOn_id)
    have hφ_deriv : ∀ r ∈ Ioo t₀ r₁,
        HasDerivAt φ (g (S r) / ((S r + η) * Real.log (1 / (S r + η))) - C') r := by
      intro r hr
      have hr_Icc : r ∈ Icc t₀ r₁ := ⟨hr.1.le, hr.2.le⟩
      have hS_deriv : HasDerivAt S (g (S r)) r := by
        have hr_pos : 0 < r := ht₀_Icc.1.trans_lt hr.1
        have hcont_at : ContinuousAt (fun x => g (S x)) r :=
          (hgS_cont.continuousAt (Icc_mem_nhds hr_pos (hr.2.trans_le hr₁_le_t)))
        have hint_r : IntervalIntegrable (fun x => g (S x)) volume 0 r :=
          (hgS_cont.mono (Icc_subset_Icc_right (hr.2.le.trans hr₁_le_t))).intervalIntegrable_of_Icc hr_pos.le
        have hd := intervalIntegral.integral_hasDerivAt_right hint_r
          ((hgS_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo
            r ⟨hr_pos, lt_of_lt_of_le hr.2 hr₁_le_t⟩) hcont_at
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr_pos] with x hx
        exact hInt x hx.le
      have h1 : HasDerivAt (fun x => S x + η) (g (S r)) r := hS_deriv.add_const η
      have hsum_pos : 0 < S r + η := (hstep_bound r hr_Icc).1
      have hlog_pos : 0 < Real.log (1 / (S r + η)) := by linarith [hlog_pos_Icc r hr_Icc]
      have h2 : HasDerivAt (fun x => 1 / (S x + η)) ((0 * (S r + η) - 1 * g (S r)) / (S r + η) ^ 2) r :=
        (hasDerivAt_const r (1 : ℝ)).div h1 hsum_pos.ne'
      have h3 : HasDerivAt (fun x => Real.log (1 / (S x + η)))
          (((0 * (S r + η) - 1 * g (S r)) / (S r + η) ^ 2) / (1 / (S r + η))) r :=
        h2.log (div_pos one_pos hsum_pos).ne'
      have h4 : HasDerivAt (fun x => -Real.log (Real.log (1 / (S x + η))))
          (-((((0 * (S r + η) - 1 * g (S r)) / (S r + η) ^ 2) / (1 / (S r + η))) /
            Real.log (1 / (S r + η)))) r :=
        (h3.log hlog_pos.ne').neg
      have h5 : HasDerivAt φ
          (-((((0 * (S r + η) - 1 * g (S r)) / (S r + η) ^ 2) / (1 / (S r + η))) /
            Real.log (1 / (S r + η))) - C' * 1) r :=
        h4.sub ((hasDerivAt_id r).const_mul C')
      refine h5.congr_deriv ?_
      field_simp [hsum_pos.ne', hlog_pos.ne']
      ring
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ _ hr₁_mem.1 hφ_cont fun r hr => hφ_deriv r hr
    have hc_Icc : c ∈ Icc t₀ r₁ := ⟨hc.1.le, hc.2.le⟩
    have hc_bound := (hstep_bound c hc_Icc).2.2
    have hc_den_pos : 0 < (S c + η) * Real.log (1 / (S c + η)) := by
      have h1 := (hstep_bound c hc_Icc).1
      have h2 := hlog_pos_Icc c hc_Icc
      positivity
    have hderiv_nonpos : g (S c) / ((S c + η) * Real.log (1 / (S c + η))) - C' ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hc_den_pos]
      linarith
    have hφ_le : φ r₁ ≤ φ t₀ := by
      have hr1_t0 : 0 < r₁ - t₀ := sub_pos.mpr hr₁_mem.1
      have hdiv_nonpos : (φ r₁ - φ t₀) / (r₁ - t₀) ≤ 0 := by rw [← hslope]; exact hderiv_nonpos
      have : φ r₁ - φ t₀ ≤ 0 := by
        calc φ r₁ - φ t₀ = (r₁ - t₀) * ((φ r₁ - φ t₀) / (r₁ - t₀)) :=
              (mul_div_cancel₀ _ hr1_t0.ne').symm
          _ ≤ (r₁ - t₀) * 0 := mul_le_mul_of_nonneg_left hdiv_nonpos hr1_t0.le
          _ = 0 := mul_zero _
      linarith
    have hr₁_log_le : Real.log (Real.log (1 / (S r₁ + η))) ≤ Real.log (Real.log (1 / S r₁)) := by
      have h1 : 1 / (S r₁ + η) ≤ 1 / S r₁ := div_le_div_of_nonneg_left zero_le_one hSr₁_pos (by linarith)
      have h2 : 0 < Real.log (1 / (S r₁ + η)) := by linarith [hlog_pos_Icc r₁ ⟨hr₁_mem.1.le, le_rfl⟩]
      have h3 : Real.log (1 / (S r₁ + η)) ≤ Real.log (1 / S r₁) :=
        Real.log_le_log (div_pos one_pos (by linarith)) h1
      exact Real.log_le_log h2 h3
    have hbig : max bound 2 + 1 ≤ Real.log (Real.log (1 / η)) := by
      have hinv : Real.exp (Real.exp (max bound 2 + 1)) ≤ 1 / η := by
        rw [le_div_iff₀ hη_pos]
        calc Real.exp (Real.exp (max bound 2 + 1)) * η ≤
              Real.exp (Real.exp (max bound 2 + 1)) * Real.exp (-Real.exp (max bound 2 + 1)) :=
            mul_le_mul_of_nonneg_left hη_le_exp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have h1 : Real.exp (max bound 2 + 1) ≤ Real.log (1 / η) := by
        calc Real.exp (max bound 2 + 1) = Real.log (Real.exp (Real.exp (max bound 2 + 1))) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (1 / η) := Real.log_le_log (Real.exp_pos _) hinv
      calc max bound 2 + 1 = Real.log (Real.exp (max bound 2 + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.log (1 / η)) := Real.log_le_log (Real.exp_pos _) h1
    dsimp [φ] at hφ_le
    rw [hSt₀, zero_add] at hφ_le
    have : bound + 1 ≤ Real.log (Real.log (1 / η)) := by linarith [le_max_left bound 2, hbig]
    linarith [le_max_left bound 2]
