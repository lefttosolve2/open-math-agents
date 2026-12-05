import OMAStatements.S_mo_167493

open MeasureTheory Set

namespace Counterexample_mo_167493

noncomputable def f (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * Real.sin (1 / x)

lemma continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : ∀ᶠ y in nhds x, f y = 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [mem_Iio] at hy
      simp [f, hy.le]
    exact continuousAt_const.congr (hev.mono fun _ h => h.symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq]
    simp only [f, le_refl, ↓reduceIte, sub_zero]
    split_ifs with hy0
    · simpa using hε
    · calc |y * Real.sin (1 / y)|
          = |y| * |Real.sin (1 / y)| := abs_mul _ _
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ < ε := by simpa using hy
  · have hsin : ContinuousAt (fun t : ℝ => t * Real.sin (1 / t)) x :=
      continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id hx.ne'))
    have hev : ∀ᶠ y in nhds x, f y = y * Real.sin (1 / y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [mem_Ioi] at hy
      simp [f, not_le.mpr hy]
    exact hsin.congr (hev.mono fun _ h => h.symm)

lemma memLp_f : MemLp f ⊤ (volume.restrict OMA.S_mo_167493.D) := by
  refine MemLp.of_bound continuous_f.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  rw [Real.norm_eq_abs]
  simp only [f, not_le.mpr hx0, ↓reduceIte]
  calc |x * Real.sin (1 / x)|
      = |x| * |Real.sin (1 / x)| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul (by rw [abs_of_pos hx0]; exact hx1.le)
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma nice_f : OMA.S_mo_167493.Nice f := by
  intro ε hε
  have huc : UniformContinuousOn f (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_f.continuousOn
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hδ) hn
  have hinv_lt : 1 / (n : ℝ) < δ := by
    rw [one_div_lt hn_pos hδ]
    exact hn
  let U : Fin n → Set ℝ := fun i => Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n)
  let a : Fin n → ℝ := fun i => f (((i : ℝ) + 1 / 2) / n)
  refine ⟨n, a, U, fun i => ?_, ?_⟩
  · refine ⟨isOpen_Ioo, isConnected_Ioo (by
      apply div_lt_div_of_pos_right _ hn_pos
      linarith), Ioo_subset_Ioo ?_ ?_⟩
    · positivity
    · rw [div_le_one hn_pos]
      have : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      exact this
  · let badFin : Finset ℝ := (Finset.range (n + 1)).image (fun k : ℕ => (k : ℝ) / n)
    have hzero : volume (badFin : Set ℝ) = 0 := badFin.finite_toSet.measure_zero volume
    have hae_bad : ∀ᵐ x ∂volume.restrict OMA.S_mo_167493.D, x ∉ (badFin : Set ℝ) := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      rw [Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null Set.inter_subset_left hzero
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_bad] with x hx hnbad
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hxn_pos : 0 ≤ x * n := by positivity
    set k : ℕ := Nat.floor (x * n)
    have hk_lt : k < n := by
      have hk1 : (k : ℝ) ≤ x * n := Nat.floor_le hxn_pos
      have hk2 : (k : ℝ) < n := lt_of_le_of_lt hk1 (by nlinarith)
      exact_mod_cast hk2
    have hk_ge : (k : ℝ) / n ≤ x := by
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le hxn_pos
    have hx_lt : x < ((k : ℝ) + 1) / n := by
      rw [lt_div_iff₀ hn_pos]
      exact Nat.lt_floor_add_one (x * n)
    have hx_ne : x ≠ (k : ℝ) / n := by
      intro heq
      apply hnbad
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩
    have hx_mem : x ∈ U ⟨k, hk_lt⟩ := ⟨lt_of_le_of_ne hk_ge hx_ne.symm, hx_lt⟩
    have hsum : ∑ i : Fin n, (U i).indicator (fun _ => a i) x = a ⟨k, hk_lt⟩ := by
      rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
      · simp [Set.indicator_of_mem hx_mem]
      · intro j _ hjk
        have hnot : x ∉ U j := by
          intro hj
          have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast hlt
            have h1 : x < ((j.val : ℝ) + 1) / n := hj.2
            have h2 : ((j.val : ℝ) + 1) / n ≤ (k : ℝ) / n :=
              div_le_div_of_nonneg_right hle hn_pos.le
            linarith
          · have hle : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast hgt
            have h1 : (j.val : ℝ) / n < x := hj.1
            have h2 : ((k : ℝ) + 1) / n ≤ (j.val : ℝ) / n :=
              div_le_div_of_nonneg_right hle hn_pos.le
            linarith
        simp [Set.indicator_of_notMem hnot]
      · simp
    rw [hsum]
    have hmid_in : ((k : ℝ) + 1 / 2) / n ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hn_pos]
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk_lt
        linarith
    have hdist : dist x (((k : ℝ) + 1 / 2) / n) < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h1 : (k : ℝ) / n ≤ ((k : ℝ) + 1 / 2) / n :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have h2 : ((k : ℝ) + 1 / 2) / n ≤ ((k : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hk_gt : (k : ℝ) / n < x := lt_of_le_of_ne hk_ge hx_ne.symm
      constructor
      · have : x - ((k : ℝ) + 1 / 2) / n < ((k : ℝ) + 1) / n - (k : ℝ) / n := by linarith
        have hdiff : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by ring
        linarith
      · have : ((k : ℝ) + 1 / 2) / n - x < ((k : ℝ) + 1) / n - (k : ℝ) / n := by linarith
        have hdiff : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by ring
        linarith
    exact (hδ_unif x ⟨hx0.le, hx1.le⟩ (((k : ℝ) + 1 / 2) / n) hmid_in hdist).le

private noncomputable def pt (m : ℕ) : ℝ :=
  1 / (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2)

private lemma pt_pos (m : ℕ) : 0 < pt m := by
  unfold pt
  positivity

private lemma pt_lt_one {m : ℕ} (hm : 1 ≤ m) : pt m < 1 := by
  unfold pt
  rw [div_lt_one (by positivity)]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hm' : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  nlinarith

private lemma pt_strictAnti : StrictAnti pt := by
  intro a b hab
  unfold pt
  apply one_div_lt_one_div_of_lt (by positivity)
  have hlt : ((2 * a + 1 : ℕ) : ℝ) < ((2 * b + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * a + 1 < 2 * b + 1)
  nlinarith [Real.pi_pos]

private lemma f_pt (m : ℕ) : f (pt m) = (-1 : ℝ) ^ m * pt m := by
  have hp : 0 < pt m := pt_pos m
  simp only [f, not_le.mpr hp, ↓reduceIte]
  have hinv : 1 / pt m = Real.pi / 2 + m * Real.pi := by
    rw [pt, one_div_one_div]
    push_cast
    ring
  rw [hinv, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, mul_comm]

lemma not_bv_f : ¬ ∃ g : ℝ → ℝ, f =ᵐ[volume.restrict OMA.S_mo_167493.D] g ∧
    BoundedVariationOn g OMA.S_mo_167493.D := by
  rintro ⟨g, hae, hbv⟩
  have hlt_top : eVariationOn g OMA.S_mo_167493.D ≠ ⊤ := hbv
  set M : ℝ := (eVariationOn g OMA.S_mo_167493.D).toReal
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨N0, hN0⟩ := hdiv (4 * Real.pi * (M + 1) + 10)
  set N : ℕ := max N0 2
  have hsum_big : 4 * Real.pi * (M + 1) + 1 < ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1) := by
    have := hN0 N (le_max_left _ _)
    linarith
  have hsum_4 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1 : ℝ) > 4 * Real.pi * (M + 1) := by
    have h0 : ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ) =
        1 + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1 : ℝ) := by
      have hN1 : 1 ≤ N := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hN1, Finset.range_one, Finset.sum_singleton]
      simp
    linarith
  have hsum_scaled : M < (3 / (8 * Real.pi)) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1 : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have h1 : 4 * Real.pi * (M + 1) < ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1 : ℝ) := hsum_4
    calc
      M < (3 / 2 : ℝ) * (M + 1) := by linarith
      _ = (3 / (8 * Real.pi)) * (4 * Real.pi * (M + 1)) := by field_simp; ring
      _ < (3 / (8 * Real.pi)) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1 : ℝ) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
  have hzero : volume {z : ℝ | z ∈ OMA.S_mo_167493.D ∧ f z ≠ g z} = 0 := by
    have h1 : volume.restrict OMA.S_mo_167493.D {z : ℝ | f z ≠ g z} = 0 :=
      ae_iff.mp hae
    rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at h1
  have hex_y : ∀ m : ℕ, 1 ≤ m →
      ∃ y : ℝ, y ∈ OMA.S_mo_167493.D ∧
        pt (m + 1) / 2 + pt m / 2 < y ∧
        y < pt (m - 1) / 2 + pt m / 2 ∧
        |f y - f (pt m)| ≤ pt m / 4 ∧
        f y = g y := by
    intro m hm
    have hm_pos : 0 < pt m / 4 := div_pos (pt_pos m) (by norm_num)
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp continuous_f.continuousAt _ hm_pos
    have hg1 : 0 < (pt m - pt (m + 1)) / 2 :=
      div_pos (sub_pos.mpr (pt_strictAnti (Nat.lt_succ_self m))) (by norm_num)
    have hg2 : 0 < (pt (m - 1) - pt m) / 2 := by
      have hm1 : m - 1 < m := Nat.sub_lt hm zero_lt_one
      exact div_pos (sub_pos.mpr (pt_strictAnti hm1)) (by norm_num)
    have hdx0 : 0 < pt m := pt_pos m
    have hdx1 : 0 < 1 - pt m := sub_pos.mpr (pt_lt_one hm)
    set r : ℝ := min δ (min (min ((pt m - pt (m + 1)) / 2) ((pt (m - 1) - pt m) / 2))
      (min (pt m) (1 - pt m)))
    have hr : 0 < r := lt_min hδ (lt_min (lt_min hg1 hg2) (lt_min hdx0 hdx1))
    set B : Set ℝ := Ioo (pt m - r) (pt m + r)
    have hvol_pos : 0 < volume B := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hB_sub : B ⊆ OMA.S_mo_167493.D := by
      intro z hz
      have hr1 : r ≤ pt m := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hr2 : r ≤ 1 - pt m := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hnonempty : (B ∩ {z : ℝ | f z = g z}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hB_in : B ⊆ {z : ℝ | z ∈ OMA.S_mo_167493.D ∧ f z ≠ g z} := by
        intro z hz
        refine ⟨hB_sub hz, fun heq => ?_⟩
        exact Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hz, heq⟩
      have hv0 : volume B = 0 := measure_mono_null hB_in hzero
      exact hvol_pos.ne' hv0
    obtain ⟨y, hyB, hy_eq⟩ := hnonempty
    refine ⟨y, hB_sub hyB, ?_, ?_, ?_, hy_eq⟩
    · have hr3 : r ≤ (pt m - pt (m + 1)) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [hyB.1]
    · have hr4 : r ≤ (pt (m - 1) - pt m) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [hyB.2]
    · have hdist : dist y (pt m) < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hr0 : r ≤ δ := min_le_left _ _
        constructor <;> linarith [hyB.1, hyB.2]
      exact (hδ_cont hdist).le
  choose y hy_D hy_lo hy_hi hy_f hy_eq using hex_y
  have hy_anti : ∀ a b : ℕ, (ha : 1 ≤ a) → (hab : a < b) → y b (by omega) < y a ha := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base =>
      have h1 := hy_lo a ha
      have h2 := hy_hi (a + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith
    | succ k hk ih =>
      have hstep : y (k + 1) (by omega) < y k (by omega) := by
        have h1 := hy_lo k (by omega)
        have h2 := hy_hi (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h2
        linarith
      exact lt_trans hstep ih
  let Mlen : ℕ := 2 * N
  let seq : ℕ → ℝ := fun i => y (max 1 (Mlen + 1 - i)) (le_max_left _ _)
  have hmono : Monotone seq := by
    intro i j hij
    rcases eq_or_lt_of_le (show max 1 (Mlen + 1 - j) ≤ max 1 (Mlen + 1 - i) by omega) with h | h
    · simp [seq, h]
    · exact (hy_anti _ _ (le_max_left _ _) h).le
  have hmemD : ∀ i : ℕ, seq i ∈ OMA.S_mo_167493.D :=
    fun i => hy_D _ _
  have hvar := eVariationOn.sum_le (f := g) (s := OMA.S_mo_167493.D) (n := Mlen) (u := seq) hmono hmemD
  have hle_M : ∑ i ∈ Finset.range Mlen, edist (g (seq (i + 1))) (g (seq i)) ≤ ENNReal.ofReal M := by
    refine hvar.trans ?_
    rw [ENNReal.ofReal_toReal hlt_top]
  have hreal_le : ∑ i ∈ Finset.range Mlen, |g (seq (i + 1)) - g (seq i)| ≤ M := by
    have hsum_ed : ∑ i ∈ Finset.range Mlen, ENNReal.ofReal |g (seq (i + 1)) - g (seq i)| ≤ ENNReal.ofReal M := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hle_M
      rw [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at hsum_ed
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hsum_ed
  have hterm_ge : ∀ k ∈ Finset.Ico 1 N,
      (3 / (8 * Real.pi)) / (k + 1 : ℝ) ≤
        |g (seq (2 * N - 2 * k - 1 + 1)) - g (seq (2 * N - 2 * k - 1))| := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    set idx : ℕ := 2 * N - 2 * k - 1
    have h1 : seq idx = y (2 * k + 2) (by omega) := by
      dsimp [seq, Mlen]
      have harg : max 1 (2 * N + 1 - idx) = 2 * k + 2 := by omega
      congr 1
    have h2 : seq (idx + 1) = y (2 * k + 1) (by omega) := by
      dsimp [seq, Mlen]
      have harg : max 1 (2 * N + 1 - (idx + 1)) = 2 * k + 1 := by omega
      congr 1
    rw [h1, h2, ← hy_eq (2 * k + 1) (by omega), ← hy_eq (2 * k + 2) (by omega)]
    have hf1 := hy_f (2 * k + 1) (by omega)
    have hf2 := hy_f (2 * k + 2) (by omega)
    have fp1 : f (pt (2 * k + 1)) = -pt (2 * k + 1) := by
      rw [f_pt, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      ring
    have fp2 : f (pt (2 * k + 2)) = pt (2 * k + 2) := by
      rw [f_pt, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [fp1] at hf1
    rw [fp2] at hf2
    have hfy1 : f (y (2 * k + 1) (by omega)) ≤ -(3 / 4) * pt (2 * k + 1) := by
      linarith [(abs_le.mp hf1).2]
    have hfy2 : (3 / 4) * pt (2 * k + 2) ≤ f (y (2 * k + 2) (by omega)) := by
      linarith [(abs_le.mp hf2).1]
    have hdiff : (3 / 4) * pt (2 * k + 1) ≤ |f (y (2 * k + 1) (by omega)) - f (y (2 * k + 2) (by omega))| := by
      have hp1 := pt_pos (2 * k + 1)
      have hp2 := pt_pos (2 * k + 2)
      rw [abs_of_nonpos (by linarith)]
      linarith
    refine le_trans ?_ hdiff
    unfold pt
    have h4pi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hle : ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
      exact_mod_cast (by omega : 2 * (2 * k + 1) + 1 ≤ 4 * (k + 1))
    have hdiv_le : 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hle
    have hid : (3 / 4 : ℝ) * (1 / (((2 * (2 * k + 1) + 1 : ℕ) : ℝ) * Real.pi / 2)) =
        (3 / (2 * Real.pi)) * (1 / ((2 * (2 * k + 1) + 1 : ℕ) : ℝ)) := by ring
    have hid2 : (3 / (8 * Real.pi)) / ((k : ℝ) + 1) =
        (3 / (2 * Real.pi)) * (1 / (4 * ((k : ℝ) + 1))) := by
      have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hid, hid2]
    exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  have hN2 : 2 ≤ N := le_max_right _ _
  let phi : ℕ → ℕ := fun k => 2 * N - 2 * k - 1
  have hphi_lt : ∀ k ∈ Finset.Ico 1 N, phi k ∈ Finset.range Mlen := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    dsimp [phi, Mlen]
    omega
  have hphi_inj : Set.InjOn phi (Finset.Ico 1 N : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    dsimp [phi] at hab
    omega
  have hsum_inj : ∑ k ∈ Finset.Ico 1 N, (3 / (8 * Real.pi)) / (k + 1 : ℝ) ≤
      ∑ i ∈ Finset.range Mlen, |g (seq (i + 1)) - g (seq i)| := by
    have h1 : ∑ k ∈ Finset.Ico 1 N, (3 / (8 * Real.pi)) / (k + 1 : ℝ) ≤
        ∑ k ∈ Finset.Ico 1 N, |g (seq (phi k + 1)) - g (seq (phi k))| :=
      Finset.sum_le_sum fun k hk => hterm_ge k hk
    have h2 : ∑ k ∈ Finset.Ico 1 N, |g (seq (phi k + 1)) - g (seq (phi k))| =
        ∑ i ∈ (Finset.Ico 1 N).image phi, |g (seq (i + 1)) - g (seq i)| :=
      (Finset.sum_image (f := fun i => |g (seq (i + 1)) - g (seq i)|)
        (fun a ha b hb hab => hphi_inj ha hb hab)).symm
    have hsub : (Finset.Ico 1 N).image phi ⊆ Finset.range Mlen := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      exact hphi_lt k hk
    have h3 : ∑ i ∈ (Finset.Ico 1 N).image phi, |g (seq (i + 1)) - g (seq i)| ≤
        ∑ i ∈ Finset.range Mlen, |g (seq (i + 1)) - g (seq i)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    exact h1.trans (le_trans h2.le h3)
  have hsum_scaled' : M < ∑ k ∈ Finset.Ico 1 N, (3 / (8 * Real.pi)) / (k + 1 : ℝ) := by
    simpa [Finset.mul_sum, mul_one_div, div_eq_mul_inv] using hsum_scaled
  linarith [hsum_scaled', hsum_inj, hreal_le]

end Counterexample_mo_167493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro h
  exact Counterexample_mo_167493.not_bv_f
    ((h Counterexample_mo_167493.f Counterexample_mo_167493.memLp_f).mp Counterexample_mo_167493.nice_f)
