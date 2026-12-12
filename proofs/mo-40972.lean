import OMAStatements.S_mo_40972
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace OMA.P_mo_40972

open MeasureTheory

private lemma setIntegral_Ioc_partition
    {f : ℝ → ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hf : Measurable f) {C : ℝ} (hfb : ∀ s, |f s| ≤ C)
    {T : ℝ} (_hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, k ≤ n →
      ∑ j ∈ Finset.range k,
        ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), f s ∂ρ =
      ∫ s in Set.Ioc (0 : ℝ) ((k : ℝ) * T / (n : ℝ)), f s ∂ρ := by
  have hInt : ∀ a b : ℝ, IntegrableOn f (Set.Ioc a b) ρ := fun a b =>
    IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hfb s)
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ih hk_le]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0k : (0 : ℝ) ≤ (k : ℝ) * T / (n : ℝ) := by positivity
    have hkk1 : (k : ℝ) * T / (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * T / (n : ℝ) := by
      gcongr
      exact Nat.cast_le.mpr (Nat.le_succ k)
    have hunion :
        Set.Ioc (0 : ℝ) ((k : ℝ) * T / (n : ℝ)) ∪
          Set.Ioc ((k : ℝ) * T / (n : ℝ)) (((k + 1 : ℕ) : ℝ) * T / (n : ℝ)) =
        Set.Ioc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * T / (n : ℝ)) :=
      Set.Ioc_union_Ioc_eq_Ioc h0k hkk1
    have hdisj :
        Disjoint (Set.Ioc (0 : ℝ) ((k : ℝ) * T / (n : ℝ)))
          (Set.Ioc ((k : ℝ) * T / (n : ℝ)) (((k + 1 : ℕ) : ℝ) * T / (n : ℝ))) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc (hInt _ _) (hInt _ _)]

private lemma measure_Ioc_continuousOn
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ] {T : ℝ} (_hT : 0 ≤ T) :
    ContinuousOn (fun x : ℝ => (ρ (Set.Ioc 0 x)).toReal) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hfin : ∀ s : Set ℝ, ρ s ≠ ⊤ := fun s => measure_ne_top ρ s
  have hright : Filter.Tendsto
      (fun k : ℕ => (ρ (Set.Ioc 0 (x + 1 / ((k : ℝ) + 1)))).toReal)
      Filter.atTop (nhds ((ρ (Set.Ioc 0 x)).toReal)) := by
    have hinter : (⋂ k : ℕ, Set.Ioc (0 : ℝ) (x + 1 / ((k : ℝ) + 1))) = Set.Ioc 0 x := by
      ext y
      simp only [Set.mem_iInter, Set.mem_Ioc]
      constructor
      · intro hy
        refine ⟨(hy 0).1, ?_⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have := (hy k).2
        linarith
      · intro hy k
        exact ⟨hy.1, le_trans hy.2 (le_add_of_nonneg_right (by positivity))⟩
    have hmono : Antitone (fun k : ℕ => Set.Ioc (0 : ℝ) (x + 1 / ((k : ℝ) + 1))) := by
      intro i j hij
      apply Set.Ioc_subset_Ioc_right
      gcongr
    have hmeas : Filter.Tendsto (fun k : ℕ => ρ (Set.Ioc (0 : ℝ) (x + 1 / ((k : ℝ) + 1))))
        Filter.atTop (nhds (ρ (Set.Ioc 0 x))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Ioc.nullMeasurableSet) hmono
        ⟨0, measure_ne_top ρ _⟩
    exact (ENNReal.tendsto_toReal (hfin _)).comp hmeas
  obtain ⟨k1, hk1⟩ := Metric.tendsto_atTop.mp hright ε hε
  have hleft : ∃ k2 : ℕ,
      (ρ (Set.Ioc 0 x)).toReal - (ρ (Set.Ioc 0 (x - 1 / ((k2 : ℝ) + 1)))).toReal < ε := by
    by_cases hx0 : x ≤ 0
    · refine ⟨0, ?_⟩
      have h0 : x = 0 := le_antisymm hx0 hx.1
      subst h0
      simp [Set.Ioc_eq_empty, hε]
    · push Not at hx0
      have hunion : (⋃ k : ℕ, Set.Ioc (0 : ℝ) (x - 1 / ((k : ℝ) + 1))) = Set.Ioo 0 x := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨k, hy0, hyx⟩
          exact ⟨hy0, lt_of_le_of_lt hyx (sub_lt_self x (by positivity))⟩
        · rintro ⟨hy0, hyx⟩
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hyx)
          exact ⟨k, hy0, by linarith⟩
      have hmono_u : Monotone (fun k : ℕ => Set.Ioc (0 : ℝ) (x - 1 / ((k : ℝ) + 1))) := by
        intro i j hij
        apply Set.Ioc_subset_Ioc_right
        gcongr
      have hmeas : Filter.Tendsto (fun k : ℕ => ρ (Set.Ioc (0 : ℝ) (x - 1 / ((k : ℝ) + 1))))
          Filter.atTop (nhds (ρ (Set.Ioo 0 x))) := by
        rw [← hunion]
        exact tendsto_measure_iUnion_atTop hmono_u
      have hIoo : ρ (Set.Ioo 0 x) = ρ (Set.Ioc 0 x) := by
        have hdiff : Set.Ioc (0 : ℝ) x \ {x} = Set.Ioo 0 x := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Ioo]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2.ne⟩
        have hx_mem : {x} ⊆ Set.Ioc (0 : ℝ) x := Set.singleton_subset_iff.mpr ⟨hx0, le_rfl⟩
        rw [← hdiff, measure_sdiff hx_mem (measurableSet_singleton x).nullMeasurableSet (hfin _),
          measure_singleton, tsub_zero]
      rw [hIoo] at hmeas
      have ht := (ENNReal.tendsto_toReal (hfin _)).comp hmeas
      obtain ⟨k2, hk2⟩ := Metric.tendsto_atTop.mp ht ε hε
      refine ⟨k2, ?_⟩
      have h2 := hk2 k2 le_rfl
      dsimp only [Function.comp_apply] at h2
      rw [Real.dist_eq, abs_lt] at h2
      linarith
  obtain ⟨k2, hk2⟩ := hleft
  refine ⟨min (1 / ((k1 : ℝ) + 1)) (1 / ((k2 : ℝ) + 1)), by positivity, fun y _ hyd => ?_⟩
  rw [Real.dist_eq] at hyd ⊢
  have hk1' : |(ρ (Set.Ioc 0 (x + 1 / ((k1 : ℝ) + 1)))).toReal - (ρ (Set.Ioc 0 x)).toReal| < ε := by
    simpa [Real.dist_eq] using hk1 k1 le_rfl
  by_cases hxy : x ≤ y
  · have hsub1 : Set.Ioc (0 : ℝ) x ⊆ Set.Ioc 0 y := Set.Ioc_subset_Ioc_right hxy
    have hsub2 : Set.Ioc (0 : ℝ) y ⊆ Set.Ioc 0 (x + 1 / ((k1 : ℝ) + 1)) := by
      apply Set.Ioc_subset_Ioc_right
      have h1 : y - x < 1 / ((k1 : ℝ) + 1) := lt_of_lt_of_le (abs_lt.mp hyd).2 (min_le_left _ _)
      linarith
    have hm1 : (ρ (Set.Ioc 0 x)).toReal ≤ (ρ (Set.Ioc 0 y)).toReal :=
      ENNReal.toReal_mono (hfin _) (measure_mono hsub1)
    have hm2 : (ρ (Set.Ioc 0 y)).toReal ≤ (ρ (Set.Ioc 0 (x + 1 / ((k1 : ℝ) + 1)))).toReal :=
      ENNReal.toReal_mono (hfin _) (measure_mono hsub2)
    rw [abs_of_nonneg (sub_nonneg.mpr hm1)]
    linarith [(abs_lt.mp hk1').2]
  · push Not at hxy
    have hsub1 : Set.Ioc (0 : ℝ) y ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_right hxy.le
    have hsub2 : Set.Ioc (0 : ℝ) (x - 1 / ((k2 : ℝ) + 1)) ⊆ Set.Ioc 0 y := by
      apply Set.Ioc_subset_Ioc_right
      have h1 : x - y < 1 / ((k2 : ℝ) + 1) := by
        have := (abs_lt.mp hyd).1
        linarith [min_le_right (1 / ((k1 : ℝ) + 1)) (1 / ((k2 : ℝ) + 1))]
      linarith
    have hm1 : (ρ (Set.Ioc 0 y)).toReal ≤ (ρ (Set.Ioc 0 x)).toReal :=
      ENNReal.toReal_mono (hfin _) (measure_mono hsub1)
    have hm2 : (ρ (Set.Ioc 0 (x - 1 / ((k2 : ℝ) + 1)))).toReal ≤ (ρ (Set.Ioc 0 y)).toReal :=
      ENNReal.toReal_mono (hfin _) (measure_mono hsub2)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm1)]
    linarith

private lemma measure_Ioc_small_partition
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ j : ℕ, j < n →
      (ρ (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal < ε := by
  have huc : UniformContinuousOn (fun x : ℝ => (ρ (Set.Ioc 0 x)).toReal) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (measure_Ioc_continuousOn ρ hT.le)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hucδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : 0 < T / δ := div_pos hT hδ
    linarith
  refine ⟨N, hN_pos, fun n hn j hj => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hn)
  have htj_mem : (j : ℝ) * T / (n : ℝ) ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    nlinarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr hj.le]
  have htj1_mem : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hj]
  have hdist : dist (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)) ((j : ℝ) * T / (n : ℝ)) < δ := by
    have hdiff : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) - (j : ℝ) * T / (n : ℝ) = T / (n : ℝ) := by
      push_cast; ring
    rw [Real.dist_eq, hdiff, abs_of_pos (div_pos hT hn_pos)]
    have hn_gt : T / δ < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hδ] at hn_gt
    linarith
  have hval := hucδ _ htj1_mem _ htj_mem hdist
  have hle_t : (j : ℝ) * T / (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) := by
    gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
  have hsub : Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)) =
      Set.Ioc 0 (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)) \ Set.Ioc 0 ((j : ℝ) * T / (n : ℝ)) := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨lt_of_le_of_lt htj_mem.1 h1, h2⟩, fun ⟨_, h3⟩ => not_le_of_gt h1 h3⟩
    · rintro ⟨⟨hs0, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      by_contra hle
      push Not at hle
      exact h3 ⟨hs0, hle⟩
  have hsub_set : Set.Ioc 0 ((j : ℝ) * T / (n : ℝ)) ⊆ Set.Ioc 0 (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)) :=
    Set.Ioc_subset_Ioc_right hle_t
  rw [hsub, measure_sdiff hsub_set measurableSet_Ioc.nullMeasurableSet (measure_ne_top ρ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub_set) (measure_ne_top ρ _)]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top ρ _)
    (measure_mono hsub_set)))] at hval
  exact hval

private lemma integral_martingale_diff_sq_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → ℱ i ≤ ℱ j)
    (hℱ_le : ∀ j : ℕ, ℱ j ≤ mΩ)
    (d : ℕ → Ω → ℝ)
    (hd_lp : ∀ j : ℕ, MemLp (d j) 2 μ)
    (hd_meas : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_ce : ∀ j : ℕ, μ[d j | ℱ j] =ᵐ[μ] 0) :
    ∀ k : ℕ,
      ∫ ω, (∑ j ∈ Finset.range k, d j ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.range k, ∫ ω, (d j ω) ^ 2 ∂μ := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range k, d j ω
    have hS_meas : StronglyMeasurable[ℱ k] S := by
      refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
      have hj_le : j + 1 ≤ k := Finset.mem_range.mp hj
      exact (hd_meas j).mono (hℱ_mono hj_le)
    have hS_lp : MemLp S 2 μ := by
      have : S = ∑ j ∈ Finset.range k, d j := by ext ω; simp [S]
      rw [this]
      exact memLp_finsetSum' _ fun j _ => hd_lp j
    have hSdk_int : Integrable (fun ω => S ω * d k ω) μ := hS_lp.integrable_mul (hd_lp k)
    have hS2_int : Integrable (fun ω => (S ω) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hS_lp.aestronglyMeasurable).mp hS_lp
    have hdk2_int : Integrable (fun ω => (d k ω) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hd_lp k).aestronglyMeasurable).mp (hd_lp k)
    have hcross : ∫ ω, S ω * d k ω ∂μ = 0 := by
      have h1 : ∫ ω, S ω * d k ω ∂μ = ∫ ω, μ[S * d k | ℱ k] ω ∂μ :=
        (integral_condExp (hℱ_le k)).symm
      have h2 : μ[S * d k | ℱ k] =ᵐ[μ] S * μ[d k | ℱ k] :=
        condExp_mul_of_stronglyMeasurable_left hS_meas hSdk_int ((hd_lp k).integrable (by norm_num))
      have h3 : S * μ[d k | ℱ k] =ᵐ[μ] 0 := by
        filter_upwards [hd_ce k] with ω hω
        simp [hω]
      rw [h1, integral_congr_ae (h2.trans h3)]
      simp
    calc ∫ ω, (∑ j ∈ Finset.range (k + 1), d j ω) ^ 2 ∂μ
        = ∫ ω, ((S ω) ^ 2 + (2 * (S ω * d k ω) + (d k ω) ^ 2)) ∂μ :=
            integral_congr_ae (ae_of_all _ fun ω => by
              dsimp only
              rw [Finset.sum_range_succ]
              change (S ω + d k ω) ^ 2 = _
              ring)
      _ = ∫ ω, (S ω) ^ 2 ∂μ + ∫ ω, (2 * (S ω * d k ω) + (d k ω) ^ 2) ∂μ :=
            integral_add hS2_int ((hSdk_int.const_mul 2).add hdk2_int)
      _ = ∫ ω, (S ω) ^ 2 ∂μ + (∫ ω, 2 * (S ω * d k ω) ∂μ + ∫ ω, (d k ω) ^ 2 ∂μ) := by
            rw [integral_add (hSdk_int.const_mul 2) hdk2_int]
      _ = ∑ j ∈ Finset.range (k + 1), ∫ ω, (d j ω) ^ 2 ∂μ := by
            rw [integral_const_mul, hcross, Finset.sum_range_succ, ← ih]
            change ∫ ω, (S ω) ^ 2 ∂μ + (2 * 0 + ∫ ω, (d k ω) ^ 2 ∂μ) =
              ∫ ω, (S ω) ^ 2 ∂μ + ∫ ω, (d k ω) ^ 2 ∂μ
            ring

private lemma integral_sub_condExp_sq_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  have hg_lp : MemLp (μ[f | m]) 2 μ := hf.condExp (by norm_num)
  have hd_lp : MemLp (f - μ[f | m]) 2 μ := hf.sub hg_lp
  have hdg_int : Integrable (fun ω => (f ω - μ[f | m] ω) * μ[f | m] ω) μ :=
    hd_lp.integrable_mul hg_lp
  have hd2_int : Integrable (fun ω => (f ω - μ[f | m] ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hd_lp.aestronglyMeasurable).mp hd_lp
  have hg2_int : Integrable (fun ω => (μ[f | m] ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg_lp.aestronglyMeasurable).mp hg_lp
  have hd_ce : μ[f - μ[f | m] | m] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hf.integrable (by norm_num)) (integrable_condExp (m := m) (f := f)) m
    have hce : μ[μ[f | m] | m] =ᵐ[μ] μ[f | m] :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
        (integrable_condExp (m := m) (f := f)))
    filter_upwards [hsub, hce] with ω h1 h2
    change μ[f - μ[f | m] | m] ω = 0
    rw [h1]
    simp [h2]
  have hcross : ∫ ω, (f ω - μ[f | m] ω) * μ[f | m] ω ∂μ = 0 := by
    have h1 : ∫ ω, (f ω - μ[f | m] ω) * μ[f | m] ω ∂μ =
        ∫ ω, μ[(f - μ[f | m]) * μ[f | m] | m] ω ∂μ := (integral_condExp hm).symm
    have h2 : μ[(f - μ[f | m]) * μ[f | m] | m] =ᵐ[μ] μ[f - μ[f | m] | m] * μ[f | m] :=
      condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hdg_int
        (hd_lp.integrable (by norm_num))
    have h3 : μ[f - μ[f | m] | m] * μ[f | m] =ᵐ[μ] 0 := by
      filter_upwards [hd_ce] with ω hω
      simp [hω]
    rw [h1, integral_congr_ae (h2.trans h3)]
    simp
  have hint_sum : ∫ ω, (f ω) ^ 2 ∂μ =
      ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ + (2 * ∫ ω, (f ω - μ[f | m] ω) * μ[f | m] ω ∂μ +
        ∫ ω, (μ[f | m] ω) ^ 2 ∂μ) := by
    calc ∫ ω, (f ω) ^ 2 ∂μ
        = ∫ ω, ((f ω - μ[f | m] ω) ^ 2 + (2 * ((f ω - μ[f | m] ω) * μ[f | m] ω) + (μ[f | m] ω) ^ 2)) ∂μ :=
            integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ +
            ∫ ω, (2 * ((f ω - μ[f | m] ω) * μ[f | m] ω) + (μ[f | m] ω) ^ 2) ∂μ :=
            integral_add hd2_int ((hdg_int.const_mul 2).add hg2_int)
      _ = ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ +
            (2 * ∫ ω, (f ω - μ[f | m] ω) * μ[f | m] ω ∂μ + ∫ ω, (μ[f | m] ω) ^ 2 ∂μ) := by
            rw [integral_add (hdg_int.const_mul 2) hg2_int, integral_const_mul]
  rw [hint_sum, hcross]
  have hg2_nonneg : 0 ≤ ∫ ω, (μ[f | m] ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith

end OMA.P_mo_40972

theorem OMA.solution : type_of% @OMA.S_mo_40972.main := by
  intro Ω mΩ μ _ ℱ hℱ_mono hℱ_le T hT ν_pos ν_neg hνp_fin hνn_fin hνp_na hνn_na
    K hK_meas C hK_bound h_adapt h_var_sq
  open MeasureTheory in
  let ξ : ℕ → ℕ → Ω → ℝ := fun n j ω =>
    (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_pos ω)) -
    (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_neg ω))
  let totVar : Ω → ℝ := fun ω =>
    ((ν_pos ω) (Set.Ioc 0 T)).toReal + ((ν_neg ω) (Set.Ioc 0 T)).toReal
  have htotVar_nn : ∀ ω, 0 ≤ totVar ω := fun ω =>
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hξ_bound_sub : ∀ n j ω, j < n →
      |ξ n j ω| ≤ |C| * (((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal +
        ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) := by
    intro n j ω _
    have hK_le_abs : ∀ s, |K s ω| ≤ |C| := fun s => le_trans (hK_bound s ω) (le_abs_self C)
    have hpos_le : |∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_pos ω)| ≤
        |C| * ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal := by
      have := hνp_fin ω
      have h_int : IntegrableOn (fun s => K s ω)
          (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) (ν_pos ω) :=
        IntegrableOn.of_bound measure_Ioc_lt_top (hK_meas ω).aestronglyMeasurable |C|
          (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hK_le_abs s)
      have hnorm := norm_integral_le_integral_norm (f := fun s => K s ω)
        (μ := (ν_pos ω).restrict (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))))
      have hle : ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), ‖K s ω‖ ∂(ν_pos ω) ≤
          ∫ _ in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), |C| ∂(ν_pos ω) := by
        refine setIntegral_mono_on h_int.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ => ?_
        rw [Real.norm_eq_abs]; exact hK_le_abs s
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm _ |C|] at hle
      rw [Real.norm_eq_abs] at hnorm
      exact le_trans hnorm hle
    have hneg_le : |∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_neg ω)| ≤
        |C| * ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal := by
      have := hνn_fin ω
      have h_int : IntegrableOn (fun s => K s ω)
          (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) (ν_neg ω) :=
        IntegrableOn.of_bound measure_Ioc_lt_top (hK_meas ω).aestronglyMeasurable |C|
          (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hK_le_abs s)
      have hnorm := norm_integral_le_integral_norm (f := fun s => K s ω)
        (μ := (ν_neg ω).restrict (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))))
      have hle : ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), ‖K s ω‖ ∂(ν_neg ω) ≤
          ∫ _ in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), |C| ∂(ν_neg ω) := by
        refine setIntegral_mono_on h_int.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ => ?_
        rw [Real.norm_eq_abs]; exact hK_le_abs s
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm _ |C|] at hle
      rw [Real.norm_eq_abs] at hnorm
      exact le_trans hnorm hle
    calc |ξ n j ω| ≤ |∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_pos ω)| +
          |∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ω ∂(ν_neg ω)| :=
        abs_sub _ _
      _ ≤ _ := by linarith
  have hξ_bound_tot : ∀ n j ω, 0 < n → j < n → |ξ n j ω| ≤ |C| * totVar ω := by
    intro n j ω hn hj
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub : Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)) ⊆ Set.Ioc 0 T := by
      apply Set.Ioc_subset_Ioc
      · positivity
      · rw [div_le_iff₀ hn_pos]
        nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hj]
    have hp_le : ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal ≤
        ((ν_pos ω) (Set.Ioc 0 T)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hn_le : ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal ≤
        ((ν_neg ω) (Set.Ioc 0 T)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have h1 := hξ_bound_sub n j ω hj
    have hC_nn : 0 ≤ |C| := abs_nonneg C
    nlinarith
  have hξ_meas : ∀ n j, 0 < n → j < n →
      StronglyMeasurable[ℱ (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))] (ξ n j) := by
    intro n j hn hj
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0a : (0 : ℝ) ≤ (j : ℝ) * T / (n : ℝ) := by positivity
    have hab : (j : ℝ) * T / (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
    have hbT : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ T := by
      rw [div_le_iff₀ hn_pos]
      nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hj]
    exact (h_adapt _ _ h0a hab hbT).stronglyMeasurable
  have hξ_lp : ∀ n j, 0 < n → j < n → MemLp (ξ n j) 2 μ := by
    intro n j hn hj
    have hsm : StronglyMeasurable (ξ n j) :=
      (hξ_meas n j hn hj).mono (hℱ_le (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine (h_var_sq.const_mul (|C| ^ 2)).mono' (hsm.aestronglyMeasurable.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hξ_bound_tot n j ω hn hj
    calc (ξ n j ω) ^ 2 = |ξ n j ω| ^ 2 := (sq_abs _).symm
      _ ≤ (|C| * totVar ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = |C| ^ 2 * (totVar ω) ^ 2 := by ring
  have h_sum_eq : ∀ n, 0 < n → ∀ ω,
      ∑ j ∈ Finset.range n, ξ n j ω =
        (∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) - (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) := by
    intro n hn ω
    have := hνp_fin ω
    have := hνn_fin ω
    have hp := OMA.P_mo_40972.setIntegral_Ioc_partition (hK_meas ω) (fun s => hK_bound s ω)
      hT hn n le_rfl (ρ := ν_pos ω)
    have hq := OMA.P_mo_40972.setIntegral_Ioc_partition (hK_meas ω) (fun s => hK_bound s ω)
      hT hn n le_rfl (ρ := ν_neg ω)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hT_eq : (n : ℝ) * T / (n : ℝ) = T := by field_simp
    rw [hT_eq] at hp hq
    simp only [ξ, Finset.sum_sub_distrib, hp, hq]
  have h_le_sum_sq : ∀ n, 0 < n →
      ∫ ω, ((∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) - (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) -
        ∑ j ∈ Finset.range n,
          μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] ω) ^ 2 ∂μ ≤
      ∫ ω, ∑ j ∈ Finset.range n, (ξ n j ω) ^ 2 ∂μ := by
    intro n hn
    let ℱn : ℕ → MeasurableSpace Ω := fun j => ℱ (((min j n : ℕ) : ℝ) * T / (n : ℝ))
    have hℱn_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → ℱn i ≤ ℱn j := fun i j hij => by
      apply hℱ_mono
      gcongr
    have hℱn_le : ∀ j, ℱn j ≤ mΩ := fun j => hℱ_le _
    let d : ℕ → Ω → ℝ := fun j ω =>
      if hj : j < n then ξ n j ω - μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] ω else 0
    have hd_eq : ∀ j, j < n → d j = fun ω => ξ n j ω - μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] ω :=
      fun j hj => by ext ω; simp [d, hj]
    have hd_lp : ∀ j, MemLp (d j) 2 μ := fun j => by
      by_cases hj : j < n
      · rw [hd_eq j hj]
        exact (hξ_lp n j hn hj).sub ((hξ_lp n j hn hj).condExp (by norm_num))
      · have : d j = 0 := by ext ω; simp [d, hj]
        rw [this]; exact MemLp.zero
    have hd_meas : ∀ j, StronglyMeasurable[ℱn (j + 1)] (d j) := fun j => by
      by_cases hj : j < n
      · rw [hd_eq j hj]
        have hmin1 : min (j + 1) n = j + 1 := Nat.min_eq_left hj
        have hmin0 : ((j : ℝ) * T / (n : ℝ)) ≤ (((min (j + 1) n : ℕ) : ℝ) * T / (n : ℝ)) := by
          rw [hmin1]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
        have h1 : StronglyMeasurable[ℱn (j + 1)] (ξ n j) := by
          change StronglyMeasurable[ℱ (((min (j + 1) n : ℕ) : ℝ) * T / (n : ℝ))] (ξ n j)
          rw [hmin1]
          exact hξ_meas n j hn hj
        have h2 : StronglyMeasurable[ℱn (j + 1)] (μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))]) :=
          stronglyMeasurable_condExp.mono (hℱ_mono hmin0)
        exact h1.sub h2
      · have : d j = 0 := by ext ω; simp [d, hj]
        rw [this]; exact stronglyMeasurable_const
    have hd_ce : ∀ j, μ[d j | ℱn j] =ᵐ[μ] 0 := fun j => by
      by_cases hj : j < n
      · rw [hd_eq j hj]
        have hmin : ℱn j = ℱ ((j : ℝ) * T / (n : ℝ)) := by
          dsimp only [ℱn]
          rw [Nat.min_eq_left hj.le]
        rw [hmin]
        have hsub := condExp_sub ((hξ_lp n j hn hj).integrable (by norm_num)) (integrable_condExp (m := ℱ ((j : ℝ) * T / (n : ℝ))) (f := ξ n j))
          (ℱ ((j : ℝ) * T / (n : ℝ)))
        have hce : μ[μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] | ℱ ((j : ℝ) * T / (n : ℝ))] =ᵐ[μ]
            μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] :=
          Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hℱ_le _)
            stronglyMeasurable_condExp integrable_condExp)
        filter_upwards [hsub, hce] with ω h1 h2
        change μ[ξ n j - μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] | ℱ ((j : ℝ) * T / (n : ℝ))] ω = 0
        rw [h1]
        simp [h2]
      · have : d j = 0 := by ext ω; simp [d, hj]
        rw [this, condExp_zero]
    have h_orth := OMA.P_mo_40972.integral_martingale_diff_sq_sum ℱn hℱn_mono hℱn_le d
      hd_lp hd_meas hd_ce n
    have h_lhs_eq : (fun ω => ((∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) -
        (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) -
        ∑ j ∈ Finset.range n, μ[ξ n j | ℱ ((j : ℝ) * T / (n : ℝ))] ω) ^ 2) =
        (fun ω => (∑ j ∈ Finset.range n, d j ω) ^ 2) := by
      ext ω
      rw [← h_sum_eq n hn ω, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [d, Finset.mem_range.mp hj]
    rw [h_lhs_eq, h_orth]
    have h_each_le : ∀ j ∈ Finset.range n,
        ∫ ω, (d j ω) ^ 2 ∂μ ≤ ∫ ω, (ξ n j ω) ^ 2 ∂μ := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [hd_eq j hj']
      exact OMA.P_mo_40972.integral_sub_condExp_sq_le (hℱ_le _) (hξ_lp n j hn hj')
    have h_sum_int : ∫ ω, ∑ j ∈ Finset.range n, (ξ n j ω) ^ 2 ∂μ =
        ∑ j ∈ Finset.range n, ∫ ω, (ξ n j ω) ^ 2 ∂μ := by
      refine integral_finsetSum _ fun j hj => ?_
      have hlp := hξ_lp n j hn (Finset.mem_range.mp hj)
      exact (memLp_two_iff_integrable_sq hlp.aestronglyMeasurable).mp hlp
    rw [h_sum_int]
    exact Finset.sum_le_sum h_each_le
  let F : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range n, (ξ n j ω) ^ 2
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n => by
    by_cases hn : 0 < n
    · have hFeq : F n = ∑ j ∈ Finset.range n, (fun ω => (ξ n j ω) ^ 2) := by
        ext ω; simp [F]
      rw [hFeq]
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hsm := (hξ_meas n j hn (Finset.mem_range.mp hj)).mono (hℱ_le _)
      exact (hsm.pow 2).aestronglyMeasurable
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      simpa [F] using aestronglyMeasurable_const
  have hF_bound : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ |C| ^ 2 * (totVar ω) ^ 2 := fun n => by
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    by_cases hn : 0 < n
    · have h1 : ∑ j ∈ Finset.range n, (ξ n j ω) ^ 2 ≤
          ∑ j ∈ Finset.range n, (|C| * totVar ω) * |ξ n j ω| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← sq_abs (ξ n j ω), sq]
        exact mul_le_mul_of_nonneg_right (hξ_bound_tot n j ω hn (Finset.mem_range.mp hj))
          (abs_nonneg _)
      have h2 : ∑ j ∈ Finset.range n, |ξ n j ω| ≤ |C| * totVar ω := by
        have hsum_pos : ∑ j ∈ Finset.range n,
            ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
            ((ν_pos ω) (Set.Ioc 0 T)).toReal := by
          have := hνp_fin ω
          have hp := OMA.P_mo_40972.setIntegral_Ioc_partition (measurable_const (a := (1 : ℝ)))
            (fun _ => by norm_num : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1) hT hn n le_rfl (ρ := ν_pos ω)
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have hT_eq : (n : ℝ) * T / (n : ℝ) = T := by field_simp
          rw [hT_eq] at hp
          simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hp
        have hsum_neg : ∑ j ∈ Finset.range n,
            ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
            ((ν_neg ω) (Set.Ioc 0 T)).toReal := by
          have := hνn_fin ω
          have hq := OMA.P_mo_40972.setIntegral_Ioc_partition (measurable_const (a := (1 : ℝ)))
            (fun _ => by norm_num : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1) hT hn n le_rfl (ρ := ν_neg ω)
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have hT_eq : (n : ℝ) * T / (n : ℝ) = T := by field_simp
          rw [hT_eq] at hq
          simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hq
        calc ∑ j ∈ Finset.range n, |ξ n j ω|
            ≤ ∑ j ∈ Finset.range n, |C| *
                (((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal +
                 ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) :=
              Finset.sum_le_sum fun j hj => hξ_bound_sub n j ω (Finset.mem_range.mp hj)
          _ = |C| * ((∑ j ∈ Finset.range n,
                ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) +
                (∑ j ∈ Finset.range n,
                ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = |C| * totVar ω := by rw [hsum_pos, hsum_neg]
      calc ∑ j ∈ Finset.range n, (ξ n j ω) ^ 2
          ≤ (|C| * totVar ω) * ∑ j ∈ Finset.range n, |ξ n j ω| := by
            rw [Finset.mul_sum]; exact h1
        _ ≤ (|C| * totVar ω) * (|C| * totVar ω) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg C) (htotVar_nn ω))
        _ = |C| ^ 2 * (totVar ω) ^ 2 := by ring
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      simp only [F, Finset.range_zero, Finset.sum_empty]
      positivity
  have hF_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds 0) := by
    refine ae_of_all _ fun ω => ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have := hνp_fin ω
    have := hνn_fin ω
    have := hνp_na ω
    have := hνn_na ω
    let η : ℝ := ε / (2 * (|C| + 1) ^ 2 * (totVar ω + 1))
    have hη_pos : 0 < η := by
      have := htotVar_nn ω
      positivity
    obtain ⟨Np, hNp_pos, hNp⟩ := OMA.P_mo_40972.measure_Ioc_small_partition (ν_pos ω) hT hη_pos
    obtain ⟨Nn, hNn_pos, hNn⟩ := OMA.P_mo_40972.measure_Ioc_small_partition (ν_neg ω) hT hη_pos
    refine ⟨max Np Nn, fun n hn => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le hNp_pos (le_trans (le_max_left _ _) hn)
    have hmax_each : ∀ j ∈ Finset.range n, |ξ n j ω| ≤ |C| * (2 * η) := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      have hp1 := hNp n (le_trans (le_max_left _ _) hn) j hj'
      have hn1 := hNn n (le_trans (le_max_right _ _) hn) j hj'
      have hsub := hξ_bound_sub n j ω hj'
      have hC_nn : 0 ≤ |C| := abs_nonneg C
      nlinarith
    have hsum_abs : ∑ j ∈ Finset.range n, |ξ n j ω| ≤ |C| * totVar ω := by
      have hsum_pos : ∑ j ∈ Finset.range n,
          ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
          ((ν_pos ω) (Set.Ioc 0 T)).toReal := by
        have hp := OMA.P_mo_40972.setIntegral_Ioc_partition (measurable_const (a := (1 : ℝ)))
          (fun _ => by norm_num : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1) hT hn_pos n le_rfl (ρ := ν_pos ω)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hT_eq : (n : ℝ) * T / (n : ℝ) = T := by field_simp
        rw [hT_eq] at hp
        simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hp
      have hsum_neg : ∑ j ∈ Finset.range n,
          ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
          ((ν_neg ω) (Set.Ioc 0 T)).toReal := by
        have hq := OMA.P_mo_40972.setIntegral_Ioc_partition (measurable_const (a := (1 : ℝ)))
          (fun _ => by norm_num : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1) hT hn_pos n le_rfl (ρ := ν_neg ω)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hT_eq : (n : ℝ) * T / (n : ℝ) = T := by field_simp
        rw [hT_eq] at hq
        simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hq
      calc ∑ j ∈ Finset.range n, |ξ n j ω|
          ≤ ∑ j ∈ Finset.range n, |C| *
              (((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal +
               ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) :=
            Finset.sum_le_sum fun j hj => hξ_bound_sub n j ω (Finset.mem_range.mp hj)
        _ = |C| * ((∑ j ∈ Finset.range n,
              ((ν_pos ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) +
              (∑ j ∈ Finset.range n,
              ((ν_neg ω) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = |C| * totVar ω := by rw [hsum_pos, hsum_neg]
    have hF_le : F n ω < ε := by
      have h1 : F n ω ≤ ∑ j ∈ Finset.range n, (|C| * (2 * η)) * |ξ n j ω| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← sq_abs (ξ n j ω), sq]
        exact mul_le_mul_of_nonneg_right (hmax_each j hj) (abs_nonneg _)
      have h2 : (|C| * (2 * η)) * (|C| * totVar ω) < ε := by
        have htv : totVar ω < totVar ω + 1 := lt_add_one _
        have htv_nn : 0 ≤ totVar ω := htotVar_nn ω
        have hC_lt : |C| ^ 2 < (|C| + 1) ^ 2 := by nlinarith [abs_nonneg C]
        have hden : 0 < 2 * (|C| + 1) ^ 2 * (totVar ω + 1) := by positivity
        have hlt_prod : |C| ^ 2 * totVar ω < (|C| + 1) ^ 2 * (totVar ω + 1) :=
          mul_lt_mul' hC_lt.le htv htv_nn (by positivity)
        calc (|C| * (2 * η)) * (|C| * totVar ω)
            = 2 * (|C| ^ 2 * totVar ω) * η := by ring
          _ < 2 * ((|C| + 1) ^ 2 * (totVar ω + 1)) * η := by
              nlinarith
          _ = ε := by simp only [η]; field_simp
      calc F n ω ≤ (|C| * (2 * η)) * ∑ j ∈ Finset.range n, |ξ n j ω| := by
            rw [Finset.mul_sum]; exact h1
        _ ≤ (|C| * (2 * η)) * (|C| * totVar ω) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ < ε := h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hF_le
  have h_dom : Filter.Tendsto (fun n => ∫ ω, F n ω ∂μ) Filter.atTop (nhds 0) := by
    have h_int_lim := tendsto_integral_of_dominated_convergence (fun ω => |C| ^ 2 * (totVar ω) ^ 2)
      hF_meas (h_var_sq.const_mul (|C| ^ 2)) hF_bound hF_lim
    simpa using h_int_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom ?_ ?_
  · refine Filter.Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact h_le_sum_sq n hn
