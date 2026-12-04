import OMAStatements.S_mo_258235

namespace OMA.P_mo_258235

open OMA.S_mo_258235 MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn
  dsimp only
  -- First establish basic properties of quantile a b on [0, 1]:
  -- values in [0, 1] and monotone on [0, 1]!
  have hcdf_one : ∀ (a b : ℝ), 0 < a → 0 < b → cdf (betaMeasure a b) 1 = 1 := by
    intro a b ha hb
    -- betaMeasure is a probability measure supported on Icc 0 1, wait: cdf μ 1 = (μ (Iic 1)).toReal = 1!
    let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
    rw [cdf_eq_real]
    have hsupp : betaMeasure a b (Iic (1 : ℝ))ᶜ = 0 := by
      have hsub : (Iic (1 : ℝ))ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ := Set.compl_subset_compl.mpr fun x hx => hx.2
      have h0 : betaMeasure a b (Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [betaMeasure, MeasureTheory.withDensity_apply _ measurableSet_Icc.compl]
        refine MeasureTheory.setLIntegral_eq_zero measurableSet_Icc.compl ?_
        intro x hx
        have hnot : ¬ (0 < x ∧ x < 1) := fun h => hx ⟨h.1.le, h.2.le⟩
        simp [betaPDF, betaPDFReal, hnot]
      exact measure_mono_null hsub h0
    have hmeas : betaMeasure a b (Iic (1 : ℝ)) = 1 := by
      have hadd := measure_add_measure_compl (μ := betaMeasure a b) (s := Iic (1 : ℝ)) measurableSet_Iic
      rw [hsupp, add_zero, measure_univ] at hadd
      exact hadd
    simp [Measure.real, hmeas]
  have hq_mem : ∀ (a b t : ℝ), 0 < a → 0 < b → t ∈ Icc (0 : ℝ) 1 →
      quantile a b t ∈ Icc (0 : ℝ) 1 := by
    intro a b t ha hb ⟨_, ht1⟩
    unfold quantile
    have hne : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hcdf_one a b ha hb]; exact ht1⟩
    have hbdd : BddBelow {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
      ⟨0, fun x hx => hx.1.1⟩
    exact ⟨le_csInf hne fun x hx => hx.1.1, csInf_le hbdd ⟨⟨zero_le_one, le_rfl⟩, by rw [hcdf_one a b ha hb]; exact ht1⟩⟩
  have hq_mono : ∀ (a b : ℝ), 0 < a → 0 < b →
      MonotoneOn (quantile a b) (Icc (0 : ℝ) 1) := by
    intro a b ha hb s hs t ht hst
    unfold quantile
    have hne_t : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x}.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hcdf_one a b ha hb]; exact ht.2⟩
    have hbdd_s : BddBelow {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ s ≤ cdf (betaMeasure a b) x} :=
      ⟨0, fun x hx => hx.1.1⟩
    exact csInf_le_csInf hbdd_s hne_t fun x hx => ⟨hx.1, hst.trans hx.2⟩
  let f : ℝ → ℝ := fun t => quantile a₁ b₁ t * quantile a₂ b₂ t
  have hf_mem : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1 := by
    intro t ht
    have h1 := hq_mem a₁ b₁ t ha₁ hb₁ ht
    have h2 := hq_mem a₂ b₂ t ha₂ hb₂ ht
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  have hf_mono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have h1 := hq_mono a₁ b₁ ha₁ hb₁ hs ht hst
    have h2 := hq_mono a₂ b₂ ha₂ hb₂ hs ht hst
    exact mul_le_mul h1 h2 (hq_mem a₂ b₂ s ha₂ hb₂ hs).1 (hq_mem a₁ b₁ t ha₁ hb₁ ht).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Split ∫_0^1 f into ∑_{i < n} ∫_{i/n}^{(i+1)/n} f!
  have hsplit : (∫ t in (0 : ℝ)..1, f t) =
      ∑ i ∈ Finset.range n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), f t := by
    have hstep : ∀ k : ℕ, k ≤ n →
        (∫ t in (0 : ℝ)..((k : ℝ) / n), f t) =
        ∑ i ∈ Finset.range k, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), f t := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hkn : (k : ℝ) / n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (show k ≤ n by omega)) hn_pos.le
        have hkn1 : ((k + 1 : ℕ) : ℝ) / n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hk) hn_pos.le
        have hint1 : IntervalIntegrable f volume 0 ((k : ℝ) / n) := by
          have hm : MonotoneOn f (Set.uIcc 0 ((k : ℝ) / n)) := by
            rw [Set.uIcc_of_le (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
            exact hf_mono.mono (Set.Icc_subset_Icc le_rfl hkn)
          exact hm.intervalIntegrable
        have hle_step : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
        have hint2 : IntervalIntegrable f volume ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := by
          have hm : MonotoneOn f (Set.uIcc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)) := by
            rw [Set.uIcc_of_le hle_step]
            exact hf_mono.mono (Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hkn1)
          exact hm.intervalIntegrable
        simpa [Nat.cast_add, Nat.cast_one] using
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    simpa [div_self hn_pos.ne'] using hstep n le_rfl
  have hsub_le : ∀ i ∈ Finset.range n,
      f ((i : ℝ) / n) / n ≤ (∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), f t) ∧
      (∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), f t) ≤ f (((i : ℝ) + 1) / n) / n := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hlo_mem : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
        div_le_one_of_le₀ (by exact_mod_cast hi_lt.le) hn_pos.le⟩
    have hhi_mem : ((i : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi_lt) hn_pos.le⟩
    have hle : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hsub_Icc : Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc hlo_mem.1 hhi_mem.2
    have hint : IntervalIntegrable f volume ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
      have hm : MonotoneOn f (Set.uIcc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) := by
        rw [Set.uIcc_of_le hle]
        exact hf_mono.mono hsub_Icc
      exact hm.intervalIntegrable
    have hlen : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by ring
    constructor
    · have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        fun t ht => hf_mono hlo_mem (hsub_Icc ht) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
      have hmul : 1 / (n : ℝ) * f ((i : ℝ) / n) = f ((i : ℝ) / n) / n := by ring
      linarith
    · have h1 := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
        fun t ht => hf_mono (hsub_Icc ht) hhi_mem ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
      have hmul : 1 / (n : ℝ) * f (((i : ℝ) + 1) / n) = f (((i : ℝ) + 1) / n) / n := by ring
      linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hsub_le i hi).1
  · rw [hsplit, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hsub_le i hi).2
  · have htele : (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) -
        (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) = f 1 - f 0 := by
      have h1 := Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) / n)) n
      have h2 : (∑ i ∈ Finset.range n, (f (((i + 1 : ℕ) : ℝ) / n) - f ((i : ℝ) / n))) =
          (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) - (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
      rw [← h2, h1, div_self hn_pos.ne', Nat.cast_zero, zero_div]
    rw [← sub_div, htele]
    have h0 := hf_mem 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hf_mem 1 ⟨zero_le_one, le_rfl⟩
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

end OMA.P_mo_258235

theorem OMA.solution : type_of% @OMA.S_mo_258235.main :=
  OMA.P_mo_258235.solution
