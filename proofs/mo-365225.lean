import OMAStatements.S_mo_365225
import Mathlib

noncomputable section

namespace OMA.S_mo_365225_Proof

open OMA.S_mo_365225 MeasureTheory Filter Topology
open scoped Classical

private def K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def μ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict K

private def hStep (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 1)

private def evenStrip (n k : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((2 * k : ℝ) * hStep n) ((2 * k + 1 : ℝ) * hStep n) ×ˢ Set.Icc (0 : ℝ) 1

private def oddStrip (n k : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((2 * k + 1 : ℝ) * hStep n) ((2 * k + 2 : ℝ) * hStep n) ×ˢ Set.Icc (0 : ℝ) 1

private def A (n : ℕ) : Set (ℝ × ℝ) := ⋃ k ∈ Finset.range (2 ^ n), evenStrip n k

private def O (n : ℕ) : Set (ℝ × ℝ) := ⋃ k ∈ Finset.range (2 ^ n), oddStrip n k

private def B (n : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) (1 / (n + 2 : ℝ)) ×ˢ Set.Icc (0 : ℝ) (1 / (n + 2 : ℝ))

private def ξ (_n : ℕ) (_ : ℝ × ℝ) : ENNReal := 1

private def lam (n : ℕ) (p : ℝ × ℝ) : ENNReal :=
  (if p ∈ A n then (1 : ENNReal) else 3) +
    (if p ∈ B n then ENNReal.ofReal ((n + 2 : ℝ) ^ 2) else 0)

private def Ξ : Measure (ℝ × ℝ) := μ

private def Λ : Measure (ℝ × ℝ) := (2 : ENNReal) • μ + Measure.dirac (0, 0)

private def κ : Measure (ℝ × ℝ) := ((2 : ENNReal) / 3) • μ

private lemma isCompact_K : IsCompact K := isCompact_Icc.prod isCompact_Icc

private lemma measurableSet_K : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc

private lemma measurableSet_A (n : ℕ) : MeasurableSet (A n) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico.prod measurableSet_Icc

private lemma measurableSet_O (n : ℕ) : MeasurableSet (O n) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico.prod measurableSet_Icc

private lemma measurableSet_B (n : ℕ) : MeasurableSet (B n) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_K : (volume : Measure (ℝ × ℝ)) K = 1 := by
  rw [K, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma μ_univ : μ Set.univ = 1 := by
  simp [μ, volume_K]

private lemma μ_singleton_zero : μ ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
  have hle : μ ({(0, 0)} : Set (ℝ × ℝ)) ≤ volume ({(0, 0)} : Set (ℝ × ℝ)) :=
    Measure.restrict_le_self _
  have hv : (volume : Measure (ℝ × ℝ)) ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by simp
  rw [hv] at hle
  exact le_antisymm hle bot_le

private lemma isFiniteMeasure_μ : IsFiniteMeasure μ :=
  ⟨by rw [μ_univ]; exact ENNReal.one_lt_top⟩

private lemma hStep_pos (n : ℕ) : 0 < hStep n := by
  unfold hStep; positivity

private lemma A_subset_K (n : ℕ) : A n ⊆ K := by
  intro p hp
  simp only [A, Set.mem_iUnion, Finset.mem_range, evenStrip, Set.mem_prod, Set.mem_Ico,
    Set.mem_Icc] at hp
  rcases hp with ⟨k, hk, ⟨h1, h2⟩, h3, h4⟩
  have hstep : 0 < hStep n := hStep_pos n
  refine ⟨⟨?_, ?_⟩, h3, h4⟩
  · have : (0 : ℝ) ≤ (2 * k : ℝ) * hStep n := by positivity
    linarith
  · have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hle : (2 * k + 1 : ℝ) * hStep n ≤ 1 := by
      unfold hStep
      rw [mul_one_div, div_le_one (by positivity), pow_succ]
      linarith
    linarith

private lemma O_subset_K (n : ℕ) : O n ⊆ K := by
  intro p hp
  simp only [O, Set.mem_iUnion, Finset.mem_range, oddStrip, Set.mem_prod, Set.mem_Ico,
    Set.mem_Icc] at hp
  rcases hp with ⟨k, hk, ⟨h1, h2⟩, h3, h4⟩
  have hstep : 0 < hStep n := hStep_pos n
  refine ⟨⟨?_, ?_⟩, h3, h4⟩
  · have : (0 : ℝ) ≤ (2 * k + 1 : ℝ) * hStep n := by positivity
    linarith
  · have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hle : (2 * k + 2 : ℝ) * hStep n ≤ 1 := by
      unfold hStep
      rw [mul_one_div, div_le_one (by positivity), pow_succ]
      linarith
    linarith

private lemma B_subset_K (n : ℕ) : B n ⊆ K := by
  intro p hp
  simp only [B, K, Set.mem_prod, Set.mem_Icc] at hp ⊢
  have hle : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact ⟨⟨hp.1.1, hp.1.2.trans hle⟩, ⟨hp.2.1, hp.2.2.trans hle⟩⟩

private lemma volume_B (n : ℕ) :
    (volume : Measure (ℝ × ℝ)) (B n) = ENNReal.ofReal ((1 / (n + 2 : ℝ)) ^ 2) := by
  rw [B, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), sq]

private lemma A_disjoint_O (n : ℕ) : Disjoint (A n) (O n) := by
  rw [Set.disjoint_left]
  intro p hpA hpO
  simp only [A, O, Set.mem_iUnion, Finset.mem_range, evenStrip, oddStrip, Set.mem_prod,
    Set.mem_Ico] at hpA hpO
  rcases hpA with ⟨k₁, _, ⟨h1l, h1u⟩, _⟩
  rcases hpO with ⟨k₂, _, ⟨h2l, h2u⟩, _⟩
  have hstep : 0 < hStep n := hStep_pos n
  have hlt1 : (2 * k₁ : ℝ) < (2 * k₂ + 2 : ℝ) := by nlinarith
  have hlt2 : (2 * k₂ + 1 : ℝ) < (2 * k₁ + 1 : ℝ) := by nlinarith
  have h1 : 2 * k₁ < 2 * k₂ + 2 := by exact_mod_cast hlt1
  have h2 : 2 * k₂ + 1 < 2 * k₁ + 1 := by exact_mod_cast hlt2
  omega

private lemma A_union_O (n : ℕ) :
    A n ∪ O n = Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, A, O, Set.mem_iUnion, Finset.mem_range, evenStrip, oddStrip,
    Set.mem_prod, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro (⟨k, hk, ⟨h1, h2⟩, hy⟩ | ⟨k, hk, ⟨h1, h2⟩, hy⟩)
    · have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
      have hstep : 0 < hStep n := hStep_pos n
      have hle : (2 * k + 1 : ℝ) * hStep n ≤ 1 := by
        unfold hStep; rw [mul_one_div, div_le_one (by positivity), pow_succ]; linarith
      exact ⟨⟨by nlinarith, by linarith⟩, hy⟩
    · have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
      have hstep : 0 < hStep n := hStep_pos n
      have hle : (2 * k + 2 : ℝ) * hStep n ≤ 1 := by
        unfold hStep; rw [mul_one_div, div_le_one (by positivity), pow_succ]; linarith
      exact ⟨⟨by nlinarith, by linarith⟩, hy⟩
  · rintro ⟨⟨hx0, hx1⟩, hy⟩
    have hstep : 0 < hStep n := hStep_pos n
    let m : ℕ := Nat.floor (x / hStep n)
    have hm_nonneg : 0 ≤ x / hStep n := div_nonneg hx0 hstep.le
    have hm_le : (m : ℝ) ≤ x / hStep n := Nat.floor_le hm_nonneg
    have hm_lt : x / hStep n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_bound : m < 2 ^ (n + 1) := by
      have h1 : x / hStep n < (2 : ℝ) ^ (n + 1) := by
        unfold hStep
        rw [div_div_eq_mul_div, div_one]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
      exact_mod_cast lt_of_le_of_lt hm_le h1
    have hxm1 : (m : ℝ) * hStep n ≤ x := (le_div_iff₀ hstep).mp hm_le
    have hxm2 : x < ((m : ℝ) + 1) * hStep n := (div_lt_iff₀ hstep).mp hm_lt
    rcases Nat.even_or_odd' m with ⟨k, hm | hm⟩
    · rw [hm] at hm_bound hxm1 hxm2
      left
      refine ⟨k, by rw [pow_succ'] at hm_bound; omega, ⟨?_, ?_⟩, hy⟩
      · push_cast at hxm1; linarith
      · push_cast at hxm2; linarith
    · rw [hm] at hm_bound hxm1 hxm2
      right
      refine ⟨k, by rw [pow_succ'] at hm_bound; omega, ⟨?_, ?_⟩, hy⟩
      · push_cast at hxm1; linarith
      · push_cast at hxm2; linarith

private lemma mem_O_iff_sub_mem_A (n : ℕ) (p : ℝ × ℝ) :
    p ∈ O n ↔ p - (hStep n, (0 : ℝ)) ∈ A n := by
  rcases p with ⟨x, y⟩
  simp only [O, A, Set.mem_iUnion, Finset.mem_range, oddStrip, evenStrip, Prod.mk_sub_mk,
    sub_zero, Set.mem_prod, Set.mem_Ico]
  refine exists_congr fun k => exists_congr fun _ => and_congr_left fun _ => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma volume_K_diff_AUO (n : ℕ) :
    (volume : Measure (ℝ × ℝ)) (K \ (A n ∪ O n)) = 0 := by
  have hsub : K \ (A n ∪ O n) ⊆ ({(1 : ℝ)} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro ⟨x, y⟩ ⟨hK, hnot⟩
    rw [A_union_O] at hnot
    simp only [K, Set.mem_prod, Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff] at hK hnot ⊢
    refine ⟨?_, hK.2⟩
    by_contra hne
    exact hnot ⟨⟨hK.1.1, lt_of_le_of_ne hK.1.2 hne⟩, hK.2⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma tendsto_integral_A (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n => ∫ p in A n, φ p) atTop (𝓝 ((1 / 2 : ℝ) * ∫ p in K, φ p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K2 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1
  have hK2_comp : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn φ K2 :=
    hK2_comp.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn => ?_⟩
  have hstep_lt : hStep n < δ := by
    have h1 : hStep n = (1 / 2 : ℝ) ^ (n + 1) := by unfold hStep; rw [one_div_pow]
    rw [h1]
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hstep_le1 : hStep n ≤ 1 := by
    unfold hStep
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hφ_int_K : IntegrableOn φ K volume :=
    φ.continuous.continuousOn.integrableOn_compact isCompact_K
  have hφ_int_A : IntegrableOn φ (A n) volume := hφ_int_K.mono_set (A_subset_K n)
  have hφ_int_O : IntegrableOn φ (O n) volume := hφ_int_K.mono_set (O_subset_K n)
  have hsplit : ∫ p in K, φ p = (∫ p in A n, φ p) + (∫ p in O n, φ p) := by
    have hKU : ((A n ∪ O n : Set (ℝ × ℝ)) =ᵐ[volume] K) := by
      have hsub : A n ∪ O n ⊆ K := Set.union_subset (A_subset_K n) (O_subset_K n)
      exact MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], volume_K_diff_AUO n⟩
    rw [← setIntegral_congr_set hKU]
    exact setIntegral_union (A_disjoint_O n) (measurableSet_O n) hφ_int_A hφ_int_O
  have hshift : ∫ p in O n, φ p = ∫ p in A n, φ (p + (hStep n, 0)) := by
    rw [← integral_indicator (measurableSet_O n), ← integral_indicator (measurableSet_A n)]
    have heq : Set.indicator (O n) φ =
        fun p => Set.indicator (A n) (fun q => φ (q + (hStep n, 0))) (p - (hStep n, 0)) := by
      funext p
      by_cases hp : p ∈ O n
      · have hp' : p - (hStep n, 0) ∈ A n := (mem_O_iff_sub_mem_A n p).mp hp
        simp [hp, hp', sub_add_cancel]
      · have hp' : p - (hStep n, 0) ∉ A n := mt (mem_O_iff_sub_mem_A n p).mpr hp
        simp [hp, hp']
    rw [heq]
    exact MeasureTheory.integral_sub_right_eq_self _ (hStep n, 0)
  have hφ_shift_int : IntegrableOn (fun p => φ (p + (hStep n, 0))) (A n) volume := by
    have hcont : Continuous fun p : ℝ × ℝ => φ (p + (hStep n, 0)) :=
      φ.continuous.comp (continuous_id.add continuous_const)
    exact (hcont.continuousOn.integrableOn_compact isCompact_K).mono_set (A_subset_K n)
  have hdiff_eq : (∫ p in A n, φ p) - (1 / 2 : ℝ) * (∫ p in K, φ p) =
      (1 / 2 : ℝ) * ∫ p in A n, (φ p - φ (p + (hStep n, 0))) := by
    rw [hsplit, hshift, integral_sub hφ_int_A hφ_shift_int]
    ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hA_ne_top : (volume : Measure (ℝ × ℝ)) (A n) ≠ ⊤ := by
    have hle : volume (A n) ≤ volume K := measure_mono (A_subset_K n)
    rw [volume_K] at hle
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hbound : |∫ p in A n, (φ p - φ (p + (hStep n, 0)))| ≤
      ε * (volume (A n)).toReal := by
    calc |∫ p in A n, (φ p - φ (p + (hStep n, 0)))|
        = ‖∫ p in A n, (φ p - φ (p + (hStep n, 0)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in A n, ‖φ p - φ (p + (hStep n, 0))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in A n, ε := by
        refine setIntegral_mono_on (hφ_int_A.sub hφ_shift_int).norm
          (integrableOn_const hA_ne_top)
          (measurableSet_A n) fun p hp => ?_
        have hpK : p ∈ K := A_subset_K n hp
        simp only [K, Set.mem_prod, Set.mem_Icc] at hpK
        have hpK2 : p ∈ K2 := ⟨⟨hpK.1.1, by linarith [hpK.1.2]⟩, hpK.2⟩
        have hpK2' : p + (hStep n, 0) ∈ K2 := by
          simp only [K2, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add, add_zero]
          exact ⟨⟨by linarith [hpK.1.1, hStep_pos n], by linarith [hpK.1.2, hstep_le1]⟩, hpK.2⟩
        have hdist : dist p (p + (hStep n, 0)) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self, abs_zero, sub_add_cancel_left,
            abs_neg, abs_of_pos (hStep_pos n)]
          exact max_lt hstep_lt hδ
        have hlt := hδ_prop p hpK2 (p + (hStep n, 0)) hpK2' hdist
        rw [Real.dist_eq] at hlt
        exact le_of_lt (by simpa [Real.norm_eq_abs] using hlt)
      _ = ε * (volume (A n)).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hvol_le : (volume (A n)).toReal ≤ 1 := by
    have hle : volume (A n) ≤ volume K := measure_mono (A_subset_K n)
    rw [volume_K] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
  have hle_half : (1 / 2 : ℝ) * |∫ p in A n, (φ p - φ (p + (hStep n, 0)))| ≤ (1 / 2 : ℝ) * ε := by
    nlinarith
  linarith

private lemma tendsto_integral_B_bump (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * ∫ p in B n, φ p) atTop (𝓝 (φ (0, 0))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := (0, 0))) (ε / 2) (by linarith)
  rcases hcont with ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun (n : ℕ) hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have h1_lt : 1 / (n + 2 : ℝ) < δ := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / δ < (n + 2 : ℝ) := by linarith
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have hB_ne_top : (volume : Measure (ℝ × ℝ)) (B n) ≠ ⊤ := by
    rw [volume_B]; exact ENNReal.ofReal_ne_top
  have hφ_int_B : IntegrableOn φ (B n) volume :=
    φ.continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => φ (0, 0)) (B n) volume :=
    integrableOn_const hB_ne_top
  have hvol_real : (volume (B n)).toReal = (1 / (n + 2 : ℝ)) ^ 2 := by
    rw [volume_B, ENNReal.toReal_ofReal (by positivity)]
  have hmul_vol : (n + 2 : ℝ) ^ 2 * (volume (B n)).toReal = 1 := by
    rw [hvol_real]; field_simp
  have hdiff : (n + 2 : ℝ) ^ 2 * (∫ p in B n, φ p) - φ (0, 0) =
      (n + 2 : ℝ) ^ 2 * ∫ p in B n, (φ p - φ (0, 0)) := by
    rw [integral_sub hφ_int_B hconst_int, setIntegral_const, Measure.real_def, smul_eq_mul, mul_sub]
    have : (n + 2 : ℝ) ^ 2 * ((volume (B n)).toReal * φ (0, 0)) = φ (0, 0) := by
      rw [← mul_assoc, hmul_vol, one_mul]
    rw [this]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (by positivity)]
  have hbound : |∫ p in B n, (φ p - φ (0, 0))| ≤ (ε / 2) * (volume (B n)).toReal := by
    calc |∫ p in B n, (φ p - φ (0, 0))|
        = ‖∫ p in B n, (φ p - φ (0, 0))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in B n, ‖φ p - φ (0, 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in B n, (ε / 2) := by
        refine setIntegral_mono_on (hφ_int_B.sub hconst_int).norm
          (integrableOn_const hB_ne_top)
          (measurableSet_B n) fun p hp => ?_
        have hdist : dist p (0, 0) < δ := by
          rcases p with ⟨x, y⟩
          simp only [B, Set.mem_prod, Set.mem_Icc] at hp
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
            abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1]
          exact max_lt (lt_of_le_of_lt hp.1.2 h1_lt) (lt_of_le_of_lt hp.2.2 h1_lt)
        have hlt := hδ_prop hdist
        rw [Real.dist_eq] at hlt
        exact le_of_lt (by simpa [Real.norm_eq_abs] using hlt)
      _ = (ε / 2) * (volume (B n)).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hle : (n + 2 : ℝ) ^ 2 * |∫ p in B n, (φ p - φ (0, 0))| ≤ ε / 2 := by
    calc (n + 2 : ℝ) ^ 2 * |∫ p in B n, (φ p - φ (0, 0))|
        ≤ (n + 2 : ℝ) ^ 2 * ((ε / 2) * (volume (B n)).toReal) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (ε / 2) * ((n + 2 : ℝ) ^ 2 * (volume (B n)).toReal) := by ring
      _ = ε / 2 := by rw [hmul_vol, mul_one]
  linarith

private lemma measurable_ξ (n : ℕ) : Measurable (ξ n) := measurable_const

private lemma measurable_lam (n : ℕ) : Measurable (lam n) := by
  unfold lam
  refine Measurable.add ?_ ?_
  · exact Measurable.ite (measurableSet_A n) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_B n) measurable_const measurable_const

private lemma lam_toReal (n : ℕ) (p : ℝ × ℝ) :
    (lam n p).toReal = (if p ∈ A n then (1 : ℝ) else 3) +
      (if p ∈ B n then (n + 2 : ℝ) ^ 2 else 0) := by
  unfold lam
  have h1 : (if p ∈ A n then (1 : ENNReal) else 3) ≠ ⊤ := by split_ifs <;> simp
  have h2 : (if p ∈ B n then ENNReal.ofReal ((n + 2 : ℝ) ^ 2) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  rw [ENNReal.toReal_add h1 h2]
  congr 1
  · split_ifs <;> simp
  · split_ifs
    · exact ENNReal.toReal_ofReal (by positivity)
    · simp

private lemma weak_Ξ : WeaklyConverges (fun n => μ.withDensity (ξ n)) Ξ := by
  intro φ
  have hcongr : ∀ n, μ.withDensity (ξ n) = μ := fun n => by
    change μ.withDensity (fun _ => 1) = μ
    exact withDensity_one
  simp only [hcongr, Ξ]
  exact tendsto_const_nhds

private lemma weak_Λ : WeaklyConverges (fun n => μ.withDensity (lam n)) Λ := by
  intro φ
  have hφ_int_K : IntegrableOn φ K volume :=
    φ.continuous.continuousOn.integrableOn_compact isCompact_K
  have hterm : ∀ n, ∫ p, φ p ∂(μ.withDensity (lam n)) =
      3 * (∫ p in K, φ p) - 2 * (∫ p in A n, φ p) + ((n + 2 : ℝ) ^ 2) * (∫ p in B n, φ p) := by
    intro n
    have hlt : ∀ᵐ p ∂μ, lam n p < ⊤ := Filter.Eventually.of_forall fun p => by
      unfold lam
      refine ENNReal.add_lt_top.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_lam n) hlt]
    simp only [smul_eq_mul, lam_toReal, add_mul]
    have hf1 : Integrable (fun p => (if p ∈ A n then (1 : ℝ) else 3) * φ p) μ := by
      have heq : (fun p => (if p ∈ A n then (1 : ℝ) else 3) * φ p) =
          fun p => 3 * φ p - 2 * (A n).indicator φ p := by
        funext p
        by_cases hp : p ∈ A n
        · simp [hp]; ring
        · simp [hp]
      rw [heq]
      exact (hφ_int_K.const_mul 3).sub ((hφ_int_K.indicator (measurableSet_A n)).const_mul 2)
    have hf2 : Integrable (fun p => (if p ∈ B n then (n + 2 : ℝ) ^ 2 else 0) * φ p) μ := by
      have heq : (fun p => (if p ∈ B n then (n + 2 : ℝ) ^ 2 else 0) * φ p) =
          fun p => ((n + 2 : ℝ) ^ 2) * (B n).indicator φ p := by
        funext p; by_cases hp : p ∈ B n <;> simp [hp]
      rw [heq]
      exact (hφ_int_K.indicator (measurableSet_B n)).const_mul _
    rw [integral_add hf1 hf2]
    have hI1 : ∫ p, (if p ∈ A n then (1 : ℝ) else 3) * φ p ∂μ =
        3 * (∫ p in K, φ p) - 2 * (∫ p in A n, φ p) := by
      have heq : (fun p => (if p ∈ A n then (1 : ℝ) else 3) * φ p) =
          fun p => 3 * φ p - 2 * (A n).indicator φ p := by
        funext p
        by_cases hp : p ∈ A n
        · simp [hp]; ring
        · simp [hp]
      rw [heq]
      change ∫ p in K, (3 * φ p - 2 * (A n).indicator φ p) = _
      rw [integral_sub (hφ_int_K.const_mul 3) ((hφ_int_K.indicator (measurableSet_A n)).const_mul 2),
        integral_const_mul, integral_const_mul, integral_indicator (measurableSet_A n)]
      congr 2
      simp only [Measure.restrict_restrict (measurableSet_A n), Set.inter_eq_left.mpr (A_subset_K n)]
    have hI2 : ∫ p, (if p ∈ B n then (n + 2 : ℝ) ^ 2 else 0) * φ p ∂μ =
        ((n + 2 : ℝ) ^ 2) * (∫ p in B n, φ p) := by
      have heq : (fun p => (if p ∈ B n then (n + 2 : ℝ) ^ 2 else 0) * φ p) =
          fun p => ((n + 2 : ℝ) ^ 2) * (B n).indicator φ p := by
        funext p; by_cases hp : p ∈ B n <;> simp [hp]
      rw [heq, integral_const_mul, integral_indicator (measurableSet_B n)]
      congr 1
      simp only [μ, Measure.restrict_restrict (measurableSet_B n), Set.inter_eq_left.mpr (B_subset_K n)]
    rw [hI1, hI2]
  have hlim_rhs : ∫ p, φ p ∂Λ = 2 * (∫ p in K, φ p) + φ (0, 0) := by
    have : IsFiniteMeasure μ := isFiniteMeasure_μ
    have h1 : Integrable φ ((2 : ENNReal) • μ) := hφ_int_K.smul_measure (by norm_num)
    have h2 : Integrable φ (Measure.dirac (0, 0)) := integrable_dirac (by simp)
    rw [Λ, integral_add_measure h1 h2, integral_smul_measure, integral_dirac]
    simp [μ]
  simp_rw [hterm]
  rw [hlim_rhs]
  have hA := tendsto_integral_A φ
  have hB := tendsto_integral_B_bump φ
  have hcomb := ((tendsto_const_nhds (x := 3 * ∫ p in K, φ p)).sub (hA.const_mul 2)).add hB
  convert hcomb using 1
  ring

private lemma weak_κ :
    WeaklyConverges (fun n => μ.withDensity (fun x => ξ n x / lam n x)) κ := by
  intro φ
  have hφ_int_K : IntegrableOn φ K volume :=
    φ.continuous.continuousOn.integrableOn_compact isCompact_K
  let g : ℕ → ℝ × ℝ → ℝ := fun n p => (if p ∈ A n then (1 : ℝ) else 1 / 3)
  let r : ℕ → ℝ × ℝ → ℝ := fun n p => ((ξ n p / lam n p).toReal - g n p)
  have hmain : ∀ n, ∫ p, φ p ∂(μ.withDensity (fun x => ξ n x / lam n x)) =
      (1 / 3 : ℝ) * (∫ p in K, φ p) + (2 / 3 : ℝ) * (∫ p in A n, φ p) +
        ∫ p, r n p * φ p ∂μ := by
    intro n
    have hmeas : Measurable (fun x => ξ n x / lam n x) := (measurable_ξ n).div (measurable_lam n)
    have hle1 : ∀ p, ξ n p / lam n p ≤ 1 := by
      intro p
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold lam; split_ifs <;> simp))
        (Or.inr (by simp))]
      simp only [ξ, one_mul]
      unfold lam
      split_ifs <;> simp [le_add_right]
    have hlt : ∀ᵐ p ∂μ, ξ n p / lam n p < ⊤ :=
      Filter.Eventually.of_forall fun p => lt_of_le_of_lt (hle1 p) ENNReal.one_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    simp only [smul_eq_mul]
    have hdecomp : (fun p => (ξ n p / lam n p).toReal * φ p) =
        fun p => g n p * φ p + r n p * φ p := by
      funext p; dsimp only [r]; ring
    rw [hdecomp]
    have hg_int : Integrable (fun p => g n p * φ p) μ := by
      have heq : (fun p => g n p * φ p) =
          fun p => (1 / 3 : ℝ) * φ p + (2 / 3 : ℝ) * (A n).indicator φ p := by
        funext p; dsimp only [g]
        by_cases hp : p ∈ A n
        · simp [hp]; ring
        · simp [hp]
      rw [heq]
      exact (hφ_int_K.const_mul _).add ((hφ_int_K.indicator (measurableSet_A n)).const_mul _)
    have hratio_int : Integrable (fun p => (ξ n p / lam n p).toReal * φ p) μ := by
      refine Integrable.mono' hφ_int_K.norm ?_ ?_
      · exact (hmeas.ennreal_toReal.mul φ.continuous.measurable).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun p => ?_
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have h1 : (ξ n p / lam n p).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle1 p)
        nlinarith [norm_nonneg (φ p)]
    have hr_int : Integrable (fun p => r n p * φ p) μ := by
      have heq : (fun p => r n p * φ p) = fun p => (ξ n p / lam n p).toReal * φ p - g n p * φ p := by
        funext p; dsimp only [r]; ring
      rw [heq]
      exact hratio_int.sub hg_int
    rw [integral_add hg_int hr_int]
    have hIg : ∫ p, g n p * φ p ∂μ =
        (1 / 3 : ℝ) * (∫ p in K, φ p) + (2 / 3 : ℝ) * (∫ p in A n, φ p) := by
      have heq : (fun p => g n p * φ p) =
          fun p => (1 / 3 : ℝ) * φ p + (2 / 3 : ℝ) * (A n).indicator φ p := by
        funext p; dsimp only [g]
        by_cases hp : p ∈ A n
        · simp [hp]; ring
        · simp [hp]
      rw [heq]
      change ∫ p in K, ((1 / 3 : ℝ) * φ p + (2 / 3 : ℝ) * (A n).indicator φ p) = _
      rw [integral_add (hφ_int_K.const_mul _) ((hφ_int_K.indicator (measurableSet_A n)).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator (measurableSet_A n)]
      congr 2
      simp only [Measure.restrict_restrict (measurableSet_A n), Set.inter_eq_left.mpr (A_subset_K n)]
    rw [hIg]
  have hr_tendsto : Tendsto (fun n => ∫ p, r n p * φ p ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖φ‖ + 1) / ε)
    refine ⟨N, fun (n : ℕ) hn => ?_⟩
    have hr_zero : ∀ p, p ∉ B n → r n p = 0 := by
      intro p hp
      dsimp only [r, g, ξ, lam]
      simp only [hp, ↓reduceIte, add_zero]
      by_cases hpA : p ∈ A n
      · simp [hpA]
      · simp [hpA, ENNReal.toReal_inv]
    have hr_bound : ∀ p, |r n p| ≤ 1 := by
      intro p
      have h1 : (ξ n p / lam n p).toReal ≤ 1 := by
        refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
        rw [ENNReal.ofReal_one]
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold lam; split_ifs <;> simp))
          (Or.inr (by simp))]
        simp only [ξ, one_mul]
        unfold lam
        split_ifs <;> simp [le_add_right]
      have h0 : 0 ≤ (ξ n p / lam n p).toReal := ENNReal.toReal_nonneg
      have hg0 : 0 ≤ g n p := by dsimp only [g]; split_ifs <;> norm_num
      have hg1 : g n p ≤ 1 := by dsimp only [g]; split_ifs <;> norm_num
      dsimp only [r]
      rw [abs_le]
      constructor <;> linarith
    have heq_ind : (fun p => r n p * φ p) = (B n).indicator (fun p => r n p * φ p) := by
      funext p
      by_cases hp : p ∈ B n
      · simp [hp]
      · simp [hp, hr_zero p hp]
    rw [Real.dist_eq, sub_zero, heq_ind, integral_indicator (measurableSet_B n)]
    simp only [μ, Measure.restrict_restrict (measurableSet_B n), Set.inter_eq_left.mpr (B_subset_K n)]
    have hB_ne_top : (volume : Measure (ℝ × ℝ)) (B n) ≠ ⊤ := by
      rw [volume_B]; exact ENNReal.ofReal_ne_top
    have hnorm : |∫ p in B n, r n p * φ p| ≤ ‖φ‖ * (1 / (n + 2 : ℝ)) ^ 2 := by
      calc |∫ p in B n, r n p * φ p|
          = ‖∫ p in B n, r n p * φ p‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p in B n, ‖r n p * φ p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in B n, ‖φ‖ := by
          refine setIntegral_mono_on ?_
            (integrableOn_const hB_ne_top)
            (measurableSet_B n) fun p _ => ?_
          · have hmeas : Measurable (fun x => ξ n x / lam n x) := (measurable_ξ n).div (measurable_lam n)
            have hg_meas : Measurable (g n) :=
              Measurable.ite (measurableSet_A n) measurable_const measurable_const
            refine Integrable.mono'
              (integrableOn_const (C := ‖φ‖) hB_ne_top)
              ((hmeas.ennreal_toReal.sub hg_meas).mul φ.continuous.measurable).norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => ?_)
            rw [norm_norm, norm_mul, Real.norm_eq_abs]
            have hφle : ‖φ p‖ ≤ ‖φ‖ := φ.norm_coe_le_norm p
            nlinarith [hr_bound p, norm_nonneg (φ p)]
          · rw [norm_mul, Real.norm_eq_abs]
            have hφle : ‖φ p‖ ≤ ‖φ‖ := φ.norm_coe_le_norm p
            nlinarith [hr_bound p, norm_nonneg (φ p)]
        _ = ‖φ‖ * (1 / (n + 2 : ℝ)) ^ 2 := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm, volume_B,
            ENNReal.toReal_ofReal (by positivity)]
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have h1 : (‖φ‖ + 1) / ε < (n + 2 : ℝ) := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : ‖φ‖ * (1 / (n + 2 : ℝ)) ^ 2 < ε := by
      have hle_sq : (1 / (n + 2 : ℝ)) ^ 2 ≤ 1 / (n + 2 : ℝ) := by
        rw [sq]
        have : 1 / (n + 2 : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hn_pos.le]
      have h3 : ‖φ‖ / (n + 2 : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε).mp h1
        linarith
      calc ‖φ‖ * (1 / (n + 2 : ℝ)) ^ 2 ≤ ‖φ‖ * (1 / (n + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_sq (norm_nonneg φ)
        _ = ‖φ‖ / (n + 2 : ℝ) := by ring
        _ < ε := h3
    linarith
  have hlim_rhs : ∫ p, φ p ∂κ = (2 / 3 : ℝ) * ∫ p in K, φ p := by
    rw [κ, integral_smul_measure]
    simp [μ, ENNReal.toReal_div]
  simp_rw [hmain]
  rw [hlim_rhs]
  have hA := tendsto_integral_A φ
  have hcomb := ((tendsto_const_nhds (x := (1 / 3 : ℝ) * ∫ p in K, φ p)).add
    (hA.const_mul (2 / 3 : ℝ))).add hr_tendsto
  convert hcomb using 1
  ring

private lemma not_Λ_ac_μ : ¬ (Λ ≪ μ) := by
  intro hac
  have hΛ0 := hac μ_singleton_zero
  have hge : Measure.dirac ((0, 0) : ℝ × ℝ) {(0, 0)} ≤ Λ {(0, 0)} := by
    simp [Λ]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _)] at hge
  rw [hΛ0] at hge
  exact absurd (le_antisymm hge bot_le) one_ne_zero

private lemma μ_ac_Λ : μ ≪ Λ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  have hle : (2 : ENNReal) • μ s ≤ Λ s := by simp [Λ]
  rw [hs] at hle
  have h0 : (2 : ENNReal) * μ s = 0 := le_antisymm hle bot_le
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (by norm_num)
  · exact h

private lemma κ_ne_rnDeriv : κ ≠ μ.withDensity (Ξ.rnDeriv Λ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_μ
  have : IsFiniteMeasure Λ := by
    refine ⟨?_⟩
    simp only [Λ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      μ_univ, mul_one, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.one_lt_top⟩
  let f : ℝ × ℝ → ENNReal := fun p => if p = (0, 0) then 0 else (2 : ENNReal)⁻¹
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hf_ae : f =ᵐ[μ] fun _ => (2 : ENNReal)⁻¹ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ f p = (2 : ENNReal)⁻¹} ⊆ {(0, 0)} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, f] at hp
      by_contra hne
      exact hp (if_neg hne)
    exact measure_mono_null hsub μ_singleton_zero
  have hwith : Λ.withDensity f = Ξ := by
    ext s hs
    rw [withDensity_apply _ hs]
    have hlint_dir : ∫⁻ x in s, f x ∂Measure.dirac (0, 0) = 0 := by
      rw [← lintegral_indicator hs, lintegral_dirac' _ (hf_meas.indicator hs)]
      by_cases h0 : ((0, 0) : ℝ × ℝ) ∈ s <;> simp [f, h0]
    have hlint_μ : ∫⁻ x in s, f x ∂μ = (2 : ENNReal)⁻¹ * μ s := by
      have hcongr : ∫⁻ x in s, f x ∂μ = ∫⁻ _ in s, (2 : ENNReal)⁻¹ ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae hf_ae)
      rw [hcongr, setLIntegral_const]
    have hadd : ∫⁻ x in s, f x ∂Λ =
        (2 : ENNReal) * (∫⁻ x in s, f x ∂μ) + ∫⁻ x in s, f x ∂Measure.dirac (0, 0) := by
      rw [Λ, Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, lintegral_smul_measure]
      rfl
    rw [hadd, hlint_μ, hlint_dir, add_zero, ← mul_assoc]
    have h2 : (2 : ENNReal) * (2 : ENNReal)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [h2, one_mul, Ξ]
  have hrn_Λ : Ξ.rnDeriv Λ =ᵐ[Λ] f := by
    rw [← hwith]
    exact Measure.rnDeriv_withDensity Λ hf_meas
  have hrn_μ : Ξ.rnDeriv Λ =ᵐ[μ] fun _ => (2 : ENNReal)⁻¹ :=
    (μ_ac_Λ.ae_eq hrn_Λ).trans hf_ae
  have hwd_eq : μ.withDensity (Ξ.rnDeriv Λ) = ((2 : ENNReal)⁻¹) • μ := by
    rw [withDensity_congr_ae hrn_μ]
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_const]
    simp
  intro heq
  rw [hwd_eq] at heq
  have huniv := congrArg (fun ν : Measure (ℝ × ℝ) => ν Set.univ) heq
  simp only [κ, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, μ_univ, mul_one] at huniv
  have hreal := congrArg ENNReal.toReal huniv
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal

end OMA.S_mo_365225_Proof

theorem OMA.solution : type_of% @OMA.S_mo_365225.main := by
  intro hall
  open OMA.S_mo_365225 OMA.S_mo_365225_Proof MeasureTheory in
  have hfin_μ : IsFiniteMeasure μ := isFiniteMeasure_μ
  have hfin_Ξ : IsFiniteMeasure Ξ := hfin_μ
  have hfin_Λ : IsFiniteMeasure Λ := by
    refine ⟨?_⟩
    simp only [Λ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      μ_univ, mul_one, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.one_lt_top⟩
  have hfin_κ : IsFiniteMeasure κ := by
    refine ⟨?_⟩
    simp only [κ, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, μ_univ, mul_one]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hμKc : μ Kᶜ = 0 := by
    simp [μ, Measure.restrict_apply measurableSet_K.compl]
  have hΞKc : Ξ Kᶜ = 0 := hμKc
  have hΛKc : Λ Kᶜ = 0 := by
    have h0K : ((0, 0) : ℝ × ℝ) ∈ K := by simp [K]
    simp only [Λ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hμKc, mul_zero, zero_add, Measure.dirac_apply' _ measurableSet_K.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0K)]
  have hκKc : κ Kᶜ = 0 := by
    simp [κ, hμKc]
  have hpos : ∀ n x, x ∈ K → 0 < ξ n x ∧ ξ n x ≤ lam n x ∧ lam n x < ⊤ := by
    intro n x _
    refine ⟨by simp [ξ], ?_, ?_⟩
    · simp only [ξ, lam]
      split_ifs <;> simp [le_add_right]
    · unfold lam
      exact ENNReal.add_lt_top.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩
  exact κ_ne_rnDeriv (hall K ξ lam Ξ Λ κ isCompact_K measurable_ξ measurable_lam hpos
    hfin_Ξ hfin_Λ hfin_κ hΞKc hΛKc hκKc weak_Ξ weak_Λ weak_κ not_Λ_ac_μ μ_ac_Λ μ_ac_Λ)

end
