import OMAStatements.S_mo_449763
import Mathlib

namespace OMA_Proof_449763

open MeasureTheory Filter Set Topology OMA.S_mo_449763

noncomputable def J (k : ℕ) : Set ℝ :=
  Ico (1 - (1 / 2 : ℝ) ^ (k + 1)) (1 - (1 / 2 : ℝ) ^ (k + 2))

noncomputable def g0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (J k).indicator (fun _ => (3 / 2 : ℝ) ^ k) x

noncomputable def g (x : ℝ) : ℝ := g0 (Int.fract x)

noncomputable def tpt (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (m + 1)

noncomputable def K (m : ℕ) : Set ℝ :=
  Ico (tpt m * (1 - (1 / 2 : ℝ) ^ (m + 1))) (tpt m * (1 - (1 / 2 : ℝ) ^ (m + 2)))

noncomputable def Klen (m : ℕ) : ℝ := tpt m * (1 / 2 : ℝ) ^ (m + 2)

noncomputable def H (m : ℕ) : ℝ := (3 / 4 : ℝ) ^ m / Klen m

noncomputable def f (t : ℝ) : ℝ :=
  ∑' m : ℕ, (K m).indicator (fun _ => H m) t

lemma measurableSet_J (k : ℕ) : MeasurableSet (J k) := measurableSet_Ico

lemma measurableSet_K (m : ℕ) : MeasurableSet (K m) := measurableSet_Ico

lemma J_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (J j) (J k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxj hxk
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [hxj.2, hxk.1]

lemma J_subset_Ico_half_one (k : ℕ) : J k ⊆ Ico (1 / 2 : ℝ) 1 := by
  intro x hx
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma J_subset_Icc (k : ℕ) : J k ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have h := J_subset_Ico_half_one k hx
  exact ⟨by linarith [h.1], h.2.le⟩

lemma g0_eq_on_J {k : ℕ} {x : ℝ} (hx : x ∈ J k) : g0 x = (3 / 2 : ℝ) ^ k := by
  rw [g0, tsum_eq_single k]
  · simp [hx]
  · intro j hjk
    have hnot : x ∉ J j := Set.disjoint_left.mp (J_disjoint hjk.symm) hx
    simp [hnot]

lemma g0_eq_zero_of_not_mem {x : ℝ} (hx : ∀ k, x ∉ J k) : g0 x = 0 := by
  rw [g0]
  have hz : ∀ k : ℕ, (J k).indicator (fun _ => (3 / 2 : ℝ) ^ k) x = 0 := fun k => by simp [hx k]
  simp_rw [hz]
  exact tsum_zero

lemma g0_eq_zero_of_lt_half {x : ℝ} (hx : x < 1 / 2) : g0 x = 0 :=
  g0_eq_zero_of_not_mem (fun k h => by linarith [(J_subset_Ico_half_one k h).1])

lemma g0_nonneg (x : ℝ) : 0 ≤ g0 x := by
  refine tsum_nonneg (fun k => ?_)
  by_cases hx : x ∈ J k
  · simp [hx]; positivity
  · simp [hx]

lemma g_nonneg (x : ℝ) : 0 ≤ g x := g0_nonneg _

lemma g_periodic : Function.Periodic g 1 := by
  intro x
  simp [g, Int.fract_add_one]

lemma g0_measurable : Measurable g0 := by
  have hterm : ∀ k : ℕ, Measurable (fun x : ℝ => (J k).indicator (fun _ => (3 / 2 : ℝ) ^ k) x) :=
    fun k => measurable_const.indicator (measurableSet_J k)
  have hlim : Tendsto (fun N : ℕ => fun x : ℝ => ∑ k ∈ Finset.range N, (J k).indicator (fun _ => (3 / 2 : ℝ) ^ k) x)
      atTop (𝓝 g0) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hex : ∃ k, x ∈ J k
    · obtain ⟨k, hk⟩ := hex
      have hev : ∀ N ≥ k + 1, ∑ j ∈ Finset.range N, (J j).indicator (fun _ => (3 / 2 : ℝ) ^ j) x = g0 x := by
        intro N hN
        rw [g0_eq_on_J hk, Finset.sum_eq_single k]
        · simp [hk]
        · intro j _ hjk
          have hnot : x ∉ J j := Set.disjoint_left.mp (J_disjoint hjk.symm) hk
          simp [hnot]
        · intro hnot
          exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      exact tendsto_atTop_of_eventually_const hev
    · push Not at hex
      have hg0 : g0 x = 0 := g0_eq_zero_of_not_mem hex
      have hev : ∀ N ≥ 0, ∑ j ∈ Finset.range N, (J j).indicator (fun _ => (3 / 2 : ℝ) ^ j) x = g0 x := by
        intro N _
        rw [hg0]
        exact Finset.sum_eq_zero (fun j _ => by simp [hex j])
      exact tendsto_atTop_of_eventually_const hev
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum _ (fun k _ => hterm k)) hlim

lemma g_measurable : Measurable g := g0_measurable.comp measurable_fract

lemma volume_J (k : ℕ) : volume (J k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
  rw [J, Real.volume_Ico]
  congr 1
  rw [pow_succ]
  ring

lemma g_integrableOn_Icc : IntegrableOn g (Icc 0 1) volume := by
  refine ⟨g_measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hae : (fun x : ℝ => ‖g x‖ₑ) =ᵐ[volume.restrict (Icc 0 1)]
      (fun x : ℝ => ∑' k : ℕ, (J k).indicator (fun _ => ENNReal.ofReal ((3 / 2 : ℝ) ^ k)) x) := by
    have hdiff : volume ({1} : Set ℝ) = 0 := Real.volume_singleton
    have hsub : ∀ᵐ x ∂(volume.restrict (Icc 0 1)), x ∈ Ico (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hdiff] with x hx hIcc
      exact ⟨hIcc.1, lt_of_le_of_ne hIcc.2 (by simpa using hx)⟩
    filter_upwards [hsub] with x hx
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr hx
    simp only [g, hfr]
    by_cases hex : ∃ k, x ∈ J k
    · obtain ⟨k, hk⟩ := hex
      rw [g0_eq_on_J hk, tsum_eq_single k]
      · simp only [hk, indicator_of_mem]
        rw [Real.enorm_of_nonneg (by positivity)]
      · intro j hjk
        have hnot : x ∉ J j := Set.disjoint_left.mp (J_disjoint hjk.symm) hk
        simp [hnot]
    · push Not at hex
      have hg0 : g0 x = 0 := g0_eq_zero_of_not_mem hex
      rw [hg0, enorm_zero]
      symm
      exact ENNReal.tsum_eq_zero.mpr (fun k => by simp [hex k])
  rw [lintegral_congr_ae hae, lintegral_tsum (fun k => (measurable_const.indicator (measurableSet_J k)).aemeasurable)]
  have hterm : ∀ k : ℕ, ∫⁻ x in Icc 0 1, (J k).indicator (fun _ => ENNReal.ofReal ((3 / 2 : ℝ) ^ k)) x =
      ENNReal.ofReal ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) := by
    intro k
    rw [lintegral_indicator (measurableSet_J k), setLIntegral_const, Measure.restrict_apply (measurableSet_J k),
      Set.inter_eq_left.mpr (J_subset_Icc k), volume_J k,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [pow_add]; ring
    rw [h1]
    have h2 : (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    linarith [h2, show (3 / 2 : ℝ) ^ k * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) =
      (1 / 4 : ℝ) * ((3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) by ring]
  simp_rw [hterm]
  have hs : Summable (fun k : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_lt_top

lemma g_not_memLp_top : ¬ MemLp g ⊤ (volume.restrict (Icc 0 1)) := by
  intro hmem
  have htop : eLpNorm g ⊤ (volume.restrict (Icc 0 1)) < ⊤ := hmem.eLpNorm_lt_top
  set C := eLpNorm g ⊤ (volume.restrict (Icc 0 1))
  have hae : ∀ᵐ x ∂(volume.restrict (Icc 0 1)), ‖g x‖ₑ ≤ C := ae_le_eLpNormEssSup
  have hC_ne : C ≠ ⊤ := htop.ne
  have hgt : ∃ k : ℕ, C.toReal < (3 / 2 : ℝ) ^ k := by
    have hlim : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (hlim.eventually_gt_atTop C.toReal).exists
  obtain ⟨k, hk⟩ := hgt
  have hbad : ∀ x ∈ J k, ¬ (‖g x‖ₑ ≤ C) := by
    intro x hx hle
    have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [(J_subset_Icc k hx).1], (J_subset_Ico_half_one k hx).2⟩
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr hxIco
    rw [g, hfr, g0_eq_on_J hx, Real.enorm_of_nonneg (by positivity)] at hle
    have hle' : (3 / 2 : ℝ) ^ k ≤ C.toReal := by
      have := ENNReal.toReal_mono hC_ne hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  have hnull : (volume.restrict (Icc 0 1)) (J k) = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun x hx => hbad x hx) hae
  rw [Measure.restrict_apply (measurableSet_J k), Set.inter_eq_left.mpr (J_subset_Icc k), volume_J k] at hnull
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos.ne' hnull

lemma g_integrableOn_Icc_int (n : ℤ) : IntegrableOn g (Icc (n : ℝ) ((n : ℝ) + 1)) volume := by
  have hmp := measurePreserving_add_right volume (n : ℝ)
  have hpre : (fun x : ℝ => x + (n : ℝ)) ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1) = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcomp : IntegrableOn (g ∘ fun x : ℝ => x + (n : ℝ))
      ((fun x : ℝ => x + (n : ℝ)) ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1)) volume := by
    rw [hpre]
    have heq : (g ∘ fun x : ℝ => x + (n : ℝ)) = g := by
      ext x
      have h := g_periodic.int_mul n x
      simpa [Function.comp_apply, mul_one] using h
    rw [heq]
    exact g_integrableOn_Icc
  exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (n : ℝ))).mp hcomp

lemma g_integrableOn_Icc_nat (N : ℕ) : IntegrableOn g (Icc (0 : ℝ) (N : ℝ)) volume := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, Icc_self]
    exact integrableOn_singleton (hx := by simp)
  | succ N ih =>
    have hunion : Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) = Icc (0 : ℝ) (N : ℝ) ∪ Icc (N : ℝ) ((N : ℝ) + 1) := by
      ext x
      simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx : x ≤ N
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨le_of_not_ge hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], h2⟩
    rw [hunion]
    exact ih.union (g_integrableOn_Icc_int N)

lemma K_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (K j) (K k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxj hxk
  have ht_le : tpt k ≤ (1 / 2 : ℝ) * tpt j := by
    dsimp only [tpt]
    have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
      rw [pow_succ']
    linarith
  have h2 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have htk_pos : 0 < tpt k := by dsimp only [tpt]; positivity
  have htj_pos : 0 < tpt j := by dsimp only [tpt]; positivity
  have h1 : x < tpt k := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    nlinarith [hxk.2]
  have h3 : (1 / 2 : ℝ) * tpt j ≤ x := by nlinarith [hxj.1]
  linarith

lemma K_subset_Ioo (m : ℕ) : K m ⊆ Ioo (0 : ℝ) (tpt m) := by
  intro x hx
  have htm : 0 < tpt m := by dsimp only [tpt]; positivity
  have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

lemma volume_K (m : ℕ) : volume (K m) = ENNReal.ofReal (Klen m) := by
  rw [K, Real.volume_Ico]
  congr 1
  dsimp only [Klen]
  rw [pow_succ]
  ring

lemma Klen_pos (m : ℕ) : 0 < Klen m := by
  dsimp only [Klen, tpt]; positivity

lemma H_pos (m : ℕ) : 0 < H m := div_pos (by positivity) (Klen_pos m)

lemma f_eq_on_K {m : ℕ} {t : ℝ} (ht : t ∈ K m) : f t = H m := by
  rw [f, tsum_eq_single m]
  · simp [ht]
  · intro j hjm
    have hnot : t ∉ K j := Set.disjoint_left.mp (K_disjoint hjm.symm) ht
    simp [hnot]

lemma f_eq_zero_of_not_mem {t : ℝ} (ht : ∀ m, t ∉ K m) : f t = 0 := by
  rw [f]
  have hz : ∀ m : ℕ, (K m).indicator (fun _ => H m) t = 0 := fun m => by simp [ht m]
  simp_rw [hz]
  exact tsum_zero

lemma f_nonneg (t : ℝ) : 0 ≤ f t := by
  refine tsum_nonneg (fun m => ?_)
  by_cases ht : t ∈ K m
  · simp [ht, (H_pos m).le]
  · simp [ht]

lemma f_measurable : Measurable f := by
  have hterm : ∀ m : ℕ, Measurable (fun t : ℝ => (K m).indicator (fun _ => H m) t) :=
    fun m => measurable_const.indicator (measurableSet_K m)
  have hlim : Tendsto (fun N : ℕ => fun t : ℝ => ∑ m ∈ Finset.range N, (K m).indicator (fun _ => H m) t)
      atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro t
    by_cases hex : ∃ m, t ∈ K m
    · obtain ⟨m, hm⟩ := hex
      have hev : ∀ N ≥ m + 1, ∑ j ∈ Finset.range N, (K j).indicator (fun _ => H j) t = f t := by
        intro N hN
        rw [f_eq_on_K hm, Finset.sum_eq_single m]
        · simp [hm]
        · intro j _ hjm
          have hnot : t ∉ K j := Set.disjoint_left.mp (K_disjoint hjm.symm) hm
          simp [hnot]
        · intro hnot
          exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      exact tendsto_atTop_of_eventually_const hev
    · push Not at hex
      have hf0 : f t = 0 := f_eq_zero_of_not_mem hex
      have hev : ∀ N ≥ 0, ∑ j ∈ Finset.range N, (K j).indicator (fun _ => H j) t = f t := by
        intro N _
        rw [hf0]
        exact Finset.sum_eq_zero (fun j _ => by simp [hex j])
      exact tendsto_atTop_of_eventually_const hev
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum _ (fun m _ => hterm m)) hlim

lemma f_integrable : Integrable f volume := by
  refine ⟨f_measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun t : ℝ => ‖f t‖ₑ) = fun t : ℝ => ∑' m : ℕ, (K m).indicator (fun _ => ENNReal.ofReal (H m)) t := by
    ext t
    by_cases hex : ∃ m, t ∈ K m
    · obtain ⟨m, hm⟩ := hex
      rw [f_eq_on_K hm, tsum_eq_single m]
      · simp only [hm, indicator_of_mem]
        rw [Real.enorm_of_nonneg (H_pos m).le]
      · intro j hjm
        have hnot : t ∉ K j := Set.disjoint_left.mp (K_disjoint hjm.symm) hm
        simp [hnot]
    · push Not at hex
      have hf0 : f t = 0 := f_eq_zero_of_not_mem hex
      rw [hf0, enorm_zero]
      symm
      exact ENNReal.tsum_eq_zero.mpr (fun m => by simp [hex m])
  rw [heq, lintegral_tsum (fun m => (measurable_const.indicator (measurableSet_K m)).aemeasurable)]
  have hterm : ∀ m : ℕ, ∫⁻ t, (K m).indicator (fun _ => ENNReal.ofReal (H m)) t =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
    intro m
    rw [lintegral_indicator (measurableSet_K m), setLIntegral_const,
      volume_K m, ← ENNReal.ofReal_mul (H_pos m).le]
    congr 1
    dsimp only [H]
    exact div_mul_cancel₀ _ (Klen_pos m).ne'
  simp_rw [hterm]
  have hs : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  exact ENNReal.ofReal_lt_top

lemma prod_integrable (lam : ℝ) (hlam : 0 < lam) :
    Integrable (fun t => f t * g (lam * t)) volume := by
  have hlim : Tendsto (fun m : ℕ => lam * tpt m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [tpt] using h1.const_mul lam
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hM' : ∀ m ≥ M, lam * tpt m < 1 / 2 := by
    intro m hm
    have hle : tpt m ≤ tpt M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  have heq : (fun t : ℝ => f t * g (lam * t)) =
      fun t : ℝ => ∑ m ∈ Finset.range M, (K m).indicator (fun s => H m * g (lam * s)) t := by
    ext t
    by_cases hex : ∃ m, t ∈ K m
    · obtain ⟨m, hm⟩ := hex
      by_cases hmM : m < M
      · rw [f_eq_on_K hm, Finset.sum_eq_single m]
        · simp [hm]
        · intro j _ hjm
          have hnot : t ∉ K j := Set.disjoint_left.mp (K_disjoint hjm.symm) hm
          simp [hnot]
        · intro hnot
          exfalso; exact hnot (Finset.mem_range.mpr hmM)
      · push Not at hmM
        have ht_mem := K_subset_Ioo m hm
        have hlt_half : lam * t < 1 / 2 := by
          have := hM' m hmM
          nlinarith [ht_mem.2]
        have hpos : 0 < lam * t := mul_pos hlam ht_mem.1
        have hfr : Int.fract (lam * t) = lam * t := Int.fract_eq_self.mpr ⟨hpos.le, by linarith⟩
        have hg0 : g (lam * t) = 0 := by
          rw [g, hfr]
          exact g0_eq_zero_of_lt_half hlt_half
        rw [hg0, mul_zero]
        symm
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjm : j ≠ m := by rw [Finset.mem_range] at hj; omega
        have hnot : t ∉ K j := Set.disjoint_left.mp (K_disjoint hjm.symm) hm
        simp [hnot]
    · push Not at hex
      have hf0 : f t = 0 := f_eq_zero_of_not_mem hex
      rw [hf0, zero_mul]
      symm
      exact Finset.sum_eq_zero (fun j _ => by simp [hex j])
  rw [heq]
  refine integrable_finsetSum _ (fun m _ => ?_)
  rw [integrable_indicator_iff (measurableSet_K m)]
  refine Integrable.const_mul ?_ (H m)
  obtain ⟨N, hN⟩ := exists_nat_gt (lam * tpt m)
  have hsub : K m ⊆ (fun t => lam * t) ⁻¹' Icc (0 : ℝ) (N : ℝ) := by
    intro t ht
    have hmem := K_subset_Ioo m ht
    exact ⟨(mul_pos hlam hmem.1).le, by nlinarith [hmem.2]⟩
  have hind : Integrable (fun x : ℝ => (Icc (0 : ℝ) (N : ℝ)).indicator g x) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (g_integrableOn_Icc_nat N)
  have hmeas_ind : Measurable (fun x : ℝ => (Icc (0 : ℝ) (N : ℝ)).indicator g x) :=
    g_measurable.indicator measurableSet_Icc
  have hmul : Integrable (fun t : ℝ => (Icc (0 : ℝ) (N : ℝ)).indicator g (lam * t)) volume := by
    refine ⟨(hmeas_ind.comp (measurable_const_mul lam)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hmap : Measure.map (fun t : ℝ => lam * t) volume = ENNReal.ofReal |lam⁻¹| • volume :=
      Real.map_volume_mul_left hlam.ne'
    have hl : ∫⁻ t : ℝ, ‖(Icc (0 : ℝ) (N : ℝ)).indicator g (lam * t)‖ₑ ∂volume =
        ∫⁻ u : ℝ, ‖(Icc (0 : ℝ) (N : ℝ)).indicator g u‖ₑ ∂(Measure.map (fun t : ℝ => lam * t) volume) := by
      symm
      exact lintegral_map (hmeas_ind.enorm) (measurable_const_mul lam)
    rw [hl, hmap, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hind.2
  have hcomp : IntegrableOn (fun t => g (lam * t)) ((fun t => lam * t) ⁻¹' Icc (0 : ℝ) (N : ℝ)) volume := by
    rw [← integrable_indicator_iff (measurableSet_Icc.preimage (measurable_const_mul lam))]
    have heq' : ((fun t => lam * t) ⁻¹' Icc (0 : ℝ) (N : ℝ)).indicator (fun t => g (lam * t)) =
        fun t : ℝ => (Icc (0 : ℝ) (N : ℝ)).indicator g (lam * t) := by
      ext t; simp [Set.indicator]
    rw [heq']
    exact hmul
  exact hcomp.mono_set hsub

lemma no_limit : ¬ ∃ L : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hev := hL.eventually (gt_mem_nhds (lt_add_one L))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B, hB⟩ := hev
  have hlim_lam : Tendsto (fun m : ℕ => (2 : ℝ) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hlim_val : Tendsto (fun m : ℕ => (9 / 8 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev_m := (hlim_lam.eventually_ge_atTop B).and (hlim_val.eventually_gt_atTop (L + 1))
  obtain ⟨m, hm_lam, hm_val⟩ := hev_m.exists
  set lam : ℝ := (2 : ℝ) ^ (m + 1)
  have hlam_pos : 0 < lam := by positivity
  have hlam_tpt : lam * tpt m = 1 := by
    dsimp only [lam, tpt]
    rw [← mul_pow]
    norm_num
  have hlt := hB lam hm_lam
  have hge : (9 / 8 : ℝ) ^ m ≤ halfLineDilationIntegral f g lam := by
    rw [halfLineDilationIntegral]
    have hK_sub : K m ⊆ Ioi (0 : ℝ) := fun t ht => (K_subset_Ioo m ht).1
    have hint_prod : IntegrableOn (fun t => f t * g (lam * t)) (Ioi 0) volume :=
      (prod_integrable lam hlam_pos).integrableOn
    have hmono : ∫ t in K m, f t * g (lam * t) ≤ ∫ t in Ioi (0 : ℝ), f t * g (lam * t) :=
      setIntegral_mono_set hint_prod
        (Filter.Eventually.of_forall fun t => mul_nonneg (f_nonneg t) (g_nonneg _))
        (Filter.Eventually.of_forall hK_sub)
    have hconst : ∀ t ∈ K m, f t * g (lam * t) = H m * (3 / 2 : ℝ) ^ m := by
      intro t ht
      rw [f_eq_on_K ht]
      congr 1
      have hlam_in_J : lam * t ∈ J m := by
        rw [J, mem_Ico]
        have h1 : lam * (tpt m * (1 - (1 / 2 : ℝ) ^ (m + 1))) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
          rw [← mul_assoc, hlam_tpt, one_mul]
        have h2 : lam * (tpt m * (1 - (1 / 2 : ℝ) ^ (m + 2))) = 1 - (1 / 2 : ℝ) ^ (m + 2) := by
          rw [← mul_assoc, hlam_tpt, one_mul]
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hfr : Int.fract (lam * t) = lam * t := by
        have hsub := J_subset_Ico_half_one m hlam_in_J
        exact Int.fract_eq_self.mpr ⟨by linarith [hsub.1], hsub.2⟩
      rw [g, hfr, g0_eq_on_J hlam_in_J]
    have heval : ∫ t in K m, f t * g (lam * t) = (9 / 8 : ℝ) ^ m := by
      rw [setIntegral_congr_fun (measurableSet_K m) hconst, setIntegral_const,
        Measure.real_def, volume_K m, ENNReal.toReal_ofReal (Klen_pos m).le, smul_eq_mul]
      dsimp only [H]
      rw [← mul_assoc, mul_div_cancel₀ _ (Klen_pos m).ne', ← mul_pow]
      norm_num
    linarith
  linarith

theorem w_main :
    ∃ g f : ℝ → ℝ,
      NullMeasurable g volume ∧ NullMeasurable f volume ∧
      Function.Periodic g 1 ∧
      IntegrableOn g (Icc 0 1) volume ∧ ¬ MemLp g ⊤ (volume.restrict (Icc 0 1)) ∧
      Integrable f volume ∧
      (∀ lam : ℝ, 0 < lam → Integrable (fun t => f t * g (lam * t)) volume) ∧
      ((¬ ∃ L : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L)) ∨
        ∃ L M : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L) ∧
          Tendsto (runningMean g) atTop (𝓝 M) ∧
          L ≠ M * ∫ t in Ioi (0 : ℝ), f t) :=
  ⟨g, f, g_measurable.nullMeasurable, f_measurable.nullMeasurable, g_periodic,
    g_integrableOn_Icc, g_not_memLp_top, f_integrable, prod_integrable, Or.inl no_limit⟩

end OMA_Proof_449763

theorem OMA.solution : type_of% @OMA.S_mo_449763.main := OMA_Proof_449763.w_main

