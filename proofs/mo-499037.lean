import OMAStatements.S_mo_499037

open OMA.S_mo_499037 MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_499037

/-! ### 1. Exponential waiting-time distribution `G` -/

noncomputable def expDensity (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0

lemma measurable_expDensity : Measurable expDensity :=
  Measurable.ite measurableSet_Ioi
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal measurable_const

noncomputable def expMeasure : Measure ℝ :=
  volume.withDensity expDensity

lemma hasDensityOnPos_expMeasure : HasDensityOnPos expMeasure :=
  ⟨expDensity, measurable_expDensity, fun x hx => by simp [expDensity, not_lt.mpr hx], rfl⟩

lemma expMeasure_Ioc (b : ℝ) (hb : 0 ≤ b) :
    expMeasure (Set.Ioc 0 b) = ENNReal.ofReal (1 - Real.exp (-b)) := by
  rw [expMeasure, withDensity_apply _ measurableSet_Ioc]
  have h_eq : ∫⁻ x in Set.Ioc 0 b, expDensity x ∂volume =
      ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (Real.exp (-x)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    simp [expDensity, hx.1]
  rw [h_eq]
  have hint : IntegrableOn (fun x => Real.exp (-x)) (Set.Ioc 0 b) volume :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  rw [← intervalIntegral.integral_of_le hb]
  have hderiv : ∀ x ∈ Set.uIcc 0 b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun t : ℝ => (0 : ℝ) - Real.exp (-t)) (Real.exp (-x)) x :=
      ((hasDerivAt_const x (0 : ℝ)).fun_sub h1).congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 b)]
  simp [sub_neg_eq_add, neg_add_eq_sub]

lemma expMeasure_Ioo (b : ℝ) (hb : 0 ≤ b) :
    expMeasure (Set.Ioo 0 b) = ENNReal.ofReal (1 - Real.exp (-b)) := by
  have hsub : Set.Ioo (0 : ℝ) b ⊆ Set.Ioc 0 b := Set.Ioo_subset_Ioc_self
  have hdiff : Set.Ioc (0 : ℝ) b \ Set.Ioo 0 b ⊆ {b} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt, Set.mem_singleton_iff] at hx ⊢
    exact le_antisymm hx.1.2 (hx.2 hx.1.1)
  have hnull : expMeasure (Set.Ioc (0 : ℝ) b \ Set.Ioo 0 b) = 0 := by
    refine measure_mono_null hdiff ?_
    rw [expMeasure, withDensity_apply _ (measurableSet_singleton b)]
    simp
  have h_eq : expMeasure (Set.Ioo 0 b) = expMeasure (Set.Ioc 0 b) := by
    have := measure_sdiff_null hnull (s := Set.Ioc 0 b)
    rw [Set.sdiff_sdiff_cancel_left hsub] at this
    exact this
  rw [h_eq, expMeasure_Ioc b hb]

lemma isProbabilityMeasure_expMeasure : IsProbabilityMeasure expMeasure := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => (not_lt.mpr (Set.mem_Iic.mp h1)) (Set.mem_Ioi.mp h2)
  rw [huniv, measure_union hdisj measurableSet_Ioi]
  have hle : expMeasure (Set.Iic 0) = 0 := by
    rw [expMeasure, withDensity_apply _ measurableSet_Iic]
    have : ∫⁻ x in Set.Iic (0 : ℝ), expDensity x ∂volume = ∫⁻ _ in Set.Iic (0 : ℝ), 0 ∂volume :=
      setLIntegral_congr_fun measurableSet_Iic fun x hx => by
        simp [expDensity, not_lt.mpr (Set.mem_Iic.mp hx)]
    simp [this]
  rw [hle, zero_add]
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc 0 (n : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, hn⟩
    · rintro ⟨n, hx, _⟩
      exact hx
  have hmono : Monotone (fun n : ℕ => Set.Ioc (0 : ℝ) n) :=
    fun _ _ hij => Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
  rw [hIoi, hmono.measure_iUnion]
  simp_rw [fun n : ℕ => expMeasure_Ioc (n : ℝ) (Nat.cast_nonneg n)]
  apply le_antisymm
  · exact iSup_le fun n => ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-(n : ℝ))])
  · have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-(n : ℝ))))
        Filter.atTop (nhds 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hneg : Filter.Tendsto (fun n : ℕ => -(n : ℝ)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using tendsto_const_nhds.sub hexp
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n =>
      le_iSup (fun m : ℕ => ENNReal.ofReal (1 - Real.exp (-(m : ℝ)))) n)

lemma expMeasure_Ioo_ge {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ENNReal.ofReal (b / 2) ≤ expMeasure (Set.Ioo 0 b) := by
  rw [expMeasure_Ioo b hb0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : b + 1 ≤ Real.exp b := Real.add_one_le_exp b
  have hinv : Real.exp (-b) ≤ (b + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos b) (by linarith)).mpr hexp
  have h1 : b / 2 ≤ 1 - (b + 1)⁻¹ := by
    have hbpos : 0 < b + 1 := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    rw [div_add_div _ _ (by norm_num) hbpos.ne', div_le_one (by linarith)]
    nlinarith
  linarith

lemma expMeasure_Ioo_half_ge : (1 / 3 : ℝ≥0∞) ≤ expMeasure (Set.Ioo 0 (1 / 2)) := by
  rw [expMeasure_Ioo (1 / 2) (by norm_num)]
  have h3 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp (1 / 2)
  have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    calc (Real.exp (1 / 2))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      _ = 2 / 3 := by norm_num
  linarith

/-! ### 2. Truncated heavy-tailed offspring distributions `L_pmf n` -/

noncomputable def L_fun (n m : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n, if m = 100 ^ (k + 1) then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0) +
    (if m = 100 ^ (n + 1) then (1 / 2 : ℝ≥0∞) ^ n else 0)

lemma sum_half_pow_add (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hpow : (1 / 2 : ℝ≥0∞) ^ (n + 1) + (1 / 2 : ℝ≥0∞) ^ (n + 1) = (1 / 2 : ℝ≥0∞) ^ n := by
      have h2 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
        rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      calc (1 / 2 : ℝ≥0∞) ^ (n + 1) + (1 / 2 : ℝ≥0∞) ^ (n + 1)
          = (1 / 2 : ℝ≥0∞) ^ n * (1 / 2 + 1 / 2) := by ring
        _ = (1 / 2 : ℝ≥0∞) ^ n := by rw [h2, mul_one]
    rw [hpow, ih]

lemma tsum_finset_sum_ite_eq {α : Type*} (s : Finset α) (f : α → ℕ) (w : α → ℝ≥0∞) :
    ∑' m : ℕ, ∑ k ∈ s, (if m = f k then w k else 0) = ∑ k ∈ s, w k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, tsum_ite_eq, ih]

lemma hasSum_L_fun (n : ℕ) : HasSum (L_fun n) 1 := by
  have htsum : ∑' m, L_fun n m = 1 := by
    simp only [L_fun]
    rw [ENNReal.tsum_add, tsum_finset_sum_ite_eq, tsum_ite_eq]
    exact sum_half_pow_add n
  rw [← htsum]
  exact ENNReal.summable.hasSum

noncomputable def L_pmf (n : ℕ) : PMF ℕ :=
  ⟨L_fun n, hasSum_L_fun n⟩

lemma indicator_L_fun (n : ℕ) (s : Set ℕ) [DecidablePred (· ∈ s)] (m : ℕ) :
    Set.indicator s (L_fun n) m =
      (∑ k ∈ Finset.range n,
        if m = 100 ^ (k + 1) then (if 100 ^ (k + 1) ∈ s then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0)
        else 0) +
      (if m = 100 ^ (n + 1) then (if 100 ^ (n + 1) ∈ s then (1 / 2 : ℝ≥0∞) ^ n else 0)
      else 0) := by
  by_cases hm : m ∈ s
  · rw [Set.indicator_of_mem hm, L_fun]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hmk : m = 100 ^ (k + 1)
      · subst hmk; simp [hm]
      · simp [hmk]
    · by_cases hmn : m = 100 ^ (n + 1)
      · subst hmn; simp [hm]
      · simp [hmn]
  · rw [Set.indicator_of_notMem hm]
    symm
    rw [add_eq_zero]
    refine ⟨Finset.sum_eq_zero fun k _ => ?_, ?_⟩
    · by_cases hmk : m = 100 ^ (k + 1)
      · subst hmk; simp [hm]
      · simp [hmk]
    · by_cases hmn : m = 100 ^ (n + 1)
      · subst hmn; simp [hm]
      · simp [hmn]

lemma L_pmf_tail_le (n r j : ℕ) (hj : 100 ^ (r + 1) ≤ j) :
    tailProbL (L_pmf n) j ≤ (1 / 2 : ℝ) ^ (r + 1) := by
  rw [tailProbL]
  have hmeas : (L_pmf n).toMeasure (Set.Ioi j) ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) := by
    rw [PMF.toMeasure_apply_eq_tsum]
    have hcoe : (⇑(L_pmf n) : ℕ → ℝ≥0∞) = L_fun n := rfl
    rw [hcoe]
    simp_rw [indicator_L_fun n (Set.Ioi j)]
    rw [ENNReal.tsum_add, tsum_finset_sum_ite_eq, tsum_ite_eq]
    by_cases hnr : n ≤ r
    · have hzero1 : ∑ k ∈ Finset.range n,
          (if 100 ^ (k + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k + 1 ≤ r + 1 := Nat.succ_le_succ ((Finset.mem_range.mp hk).le.trans hnr)
        have hle : 100 ^ (k + 1) ≤ j :=
          (Nat.pow_le_pow_right (by norm_num) hk1).trans hj
        simp [not_lt.mpr hle]
      have hzero2 : (if 100 ^ (n + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ n else 0) = 0 := by
        have hle : 100 ^ (n + 1) ≤ j :=
          (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hnr)).trans hj
        simp [not_lt.mpr hle]
      rw [hzero1, hzero2, add_zero]
      exact bot_le
    · have hrn : r + 1 ≤ n := Nat.lt_of_not_ge hnr
      have hsplit : ∑ k ∈ Finset.range n,
          (if 100 ^ (k + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0) ≤
          ∑ k ∈ Finset.Ico (r + 1) n, (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ hrn]
        have hzero : ∑ k ∈ Finset.range (r + 1),
            (if 100 ^ (k + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k + 1 ≤ r + 1 := Finset.mem_range.mp hk
          have hle : 100 ^ (k + 1) ≤ j :=
            (Nat.pow_le_pow_right (by norm_num) hk1).trans hj
          simp [not_lt.mpr hle]
        rw [hzero, zero_add]
        exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      have htail : (∑ k ∈ Finset.Ico (r + 1) n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) +
          (1 / 2 : ℝ≥0∞) ^ n = (1 / 2 : ℝ≥0∞) ^ (r + 1) := by
        have h1 := sum_half_pow_add n
        have h2 := sum_half_pow_add (r + 1)
        rw [← Finset.sum_range_add_sum_Ico _ hrn, add_assoc] at h1
        have h_eq : ((∑ k ∈ Finset.Ico (r + 1) n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n) +
            (∑ k ∈ Finset.range (r + 1), (1 / 2 : ℝ≥0∞) ^ (k + 1)) =
            (1 / 2 : ℝ≥0∞) ^ (r + 1) +
            (∑ k ∈ Finset.range (r + 1), (1 / 2 : ℝ≥0∞) ^ (k + 1)) := by
          rw [add_comm _ (∑ k ∈ Finset.range (r + 1), _), add_comm _ (∑ k ∈ Finset.range (r + 1), _), h1, h2]
        exact (ENNReal.add_left_inj (ENNReal.sum_lt_top.mpr fun _ _ => by simp).ne).mp h_eq
      calc (∑ k ∈ Finset.range n,
              if 100 ^ (k + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0) +
            (if 100 ^ (n + 1) ∈ Set.Ioi j then (1 / 2 : ℝ≥0∞) ^ n else 0)
          ≤ (∑ k ∈ Finset.Ico (r + 1) n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n := by
            gcongr; split_ifs <;> simp
        _ = (1 / 2 : ℝ≥0∞) ^ (r + 1) := htail
  have hreal : ((L_pmf n).toMeasure (Set.Ioi j)).toReal ≤ ((1 / 2 : ℝ≥0∞) ^ (r + 1)).toReal :=
    ENNReal.toReal_mono (by simp) hmeas
  simpa using hreal

lemma tendsto_limsup_L_pmf :
    Filter.Tendsto
      (fun j : ℕ => Filter.limsup (fun n : ℕ => tailProbL (L_pmf n) j) Filter.atTop)
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun j : ℕ => Nat.log 100 j) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨100 ^ K, fun j hj => Nat.le_log_of_pow_le (by norm_num) hj⟩
  have h0 : Filter.Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (Nat.log 100 j)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · refine Filter.Eventually.of_forall fun j => ?_
    rw [Filter.limsup_eq]
    have hne : {a : ℝ | ∀ᶠ n in Filter.atTop, tailProbL (L_pmf n) j ≤ a}.Nonempty := by
      refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
      dsimp only [tailProbL]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one : (L_pmf n).toMeasure (Set.Ioi j) ≤ 1)
    exact le_csInf hne fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact ENNReal.toReal_nonneg.trans hn
  · rw [Filter.eventually_atTop]
    refine ⟨100, fun j hj => ?_⟩
    have h1 : 1 ≤ Nat.log 100 j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hj)
    have hpow : 100 ^ ((Nat.log 100 j - 1) + 1) ≤ j := by
      rw [Nat.sub_add_cancel h1]
      exact Nat.pow_log_le_self 100 (by omega)
    rw [Filter.limsup_eq]
    have hbdd : BddBelow {a : ℝ | ∀ᶠ n in Filter.atTop, tailProbL (L_pmf n) j ≤ a} :=
      ⟨0, fun b hb => by obtain ⟨n, hn⟩ := hb.exists; exact ENNReal.toReal_nonneg.trans hn⟩
    have hmem : (1 / 2 : ℝ) ^ (Nat.log 100 j) ∈
        {a : ℝ | ∀ᶠ n in Filter.atTop, tailProbL (L_pmf n) j ≤ a} := by
      refine Filter.Eventually.of_forall fun n => ?_
      have hle := L_pmf_tail_le n (Nat.log 100 j - 1) j hpow
      rwa [Nat.sub_add_cancel h1] at hle
    exact csInf_le hbdd hmem

lemma L_pmf_ge_pow (n r : ℕ) (hr : r ≤ n) :
    (1 / 2 : ℝ≥0∞) ^ r ≤ (L_pmf n).toMeasure (Set.Ici (100 ^ (r + 1))) := by
  rw [PMF.toMeasure_apply_eq_tsum]
  have hcoe : (⇑(L_pmf n) : ℕ → ℝ≥0∞) = L_fun n := rfl
  rw [hcoe]
  simp_rw [indicator_L_fun n (Set.Ici (100 ^ (r + 1)))]
  rw [ENNReal.tsum_add, tsum_finset_sum_ite_eq, tsum_ite_eq]
  have h1 : ∑ k ∈ Finset.Ico r n, (1 / 2 : ℝ≥0∞) ^ (k + 1) ≤
      ∑ k ∈ Finset.range n,
        if 100 ^ (k + 1) ∈ Set.Ici (100 ^ (r + 1)) then (1 / 2 : ℝ≥0∞) ^ (k + 1) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ hr]
    refine le_add_of_nonneg_of_le bot_le ?_
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : r + 1 ≤ k + 1 := Nat.succ_le_succ (Finset.mem_Ico.mp hk).1
    have hmem : 100 ^ (k + 1) ∈ Set.Ici (100 ^ (r + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hk'
    simp [hmem]
  have h2 : (1 / 2 : ℝ≥0∞) ^ n ≤
      if 100 ^ (n + 1) ∈ Set.Ici (100 ^ (r + 1)) then (1 / 2 : ℝ≥0∞) ^ n else 0 := by
    have hmem : 100 ^ (n + 1) ∈ Set.Ici (100 ^ (r + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hr)
    simp [hmem]
  have htail : (∑ k ∈ Finset.Ico r n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n =
      (1 / 2 : ℝ≥0∞) ^ r := by
    have ha := sum_half_pow_add n
    have hb := sum_half_pow_add r
    rw [← Finset.sum_range_add_sum_Ico _ hr, add_assoc] at ha
    have heq : ((∑ k ∈ Finset.Ico r n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n) +
        (∑ k ∈ Finset.range r, (1 / 2 : ℝ≥0∞) ^ (k + 1)) =
        (1 / 2 : ℝ≥0∞) ^ r + (∑ k ∈ Finset.range r, (1 / 2 : ℝ≥0∞) ^ (k + 1)) := by
      rw [add_comm _ (∑ k ∈ Finset.range r, _), add_comm _ (∑ k ∈ Finset.range r, _), ha, hb]
    exact (ENNReal.add_left_inj (ENNReal.sum_lt_top.mpr fun _ _ => by simp).ne).mp heq
  calc (1 / 2 : ℝ≥0∞) ^ r
      = (∑ k ∈ Finset.Ico r n, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ n := htail.symm
    _ ≤ _ := add_le_add h1 h2

/-! ### 3. Finite-tree champion construction and lower bound -/

section TreeChamp

open Classical

def nodesAt : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (Finset.range (100 ^ (m + 1))).biUnion (fun k => (nodesAt m).image (k :: ·))

def nodesUpTo (m : ℕ) : Finset (List ℕ) :=
  (Finset.range (m + 1)).biUnion nodesAt

lemma length_eq_of_mem_nodesAt {m : ℕ} {u : List ℕ} (hu : u ∈ nodesAt m) : u.length = m := by
  induction m generalizing u with
  | zero =>
    simp [nodesAt] at hu
    simp [hu]
  | succ m ih =>
    simp only [nodesAt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hu
    rcases hu with ⟨k, _, v, hv, rfl⟩
    simp [ih hv]

lemma mem_nodesUpTo_iff {m : ℕ} {u : List ℕ} :
    u ∈ nodesUpTo m ↔ ∃ r ≤ m, u ∈ nodesAt r := by
  simp [nodesUpTo]

lemma nodesUpTo_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : nodesUpTo m₁ ⊆ nodesUpTo m₂ := by
  intro u hu
  rw [mem_nodesUpTo_iff] at hu ⊢
  rcases hu with ⟨r, hr, hu⟩
  exact ⟨r, hr.trans h, hu⟩

lemma nodesUpTo_succ (m : ℕ) : nodesUpTo (m + 1) = nodesUpTo m ∪ nodesAt (m + 1) := by
  ext u
  simp only [nodesUpTo, Finset.range_add_one, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨r, rfl | hr, hu⟩
    · right; exact hu
    · left; exact ⟨r, hr, hu⟩
  · rintro (⟨r, hr, hu⟩ | hu)
    · exact ⟨r, Or.inr hr, hu⟩
    · exact ⟨m + 1, Or.inl rfl, hu⟩

lemma disjoint_nodesUpTo_nodesAt (m : ℕ) : Disjoint (nodesUpTo m) (nodesAt (m + 1)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_nodesUpTo_iff] at hu1
  rcases hu1 with ⟨r, hr, hur⟩
  have h1 := length_eq_of_mem_nodesAt hur
  have h2 := length_eq_of_mem_nodesAt hu2
  omega

lemma cons_mem_nodesAt_succ {m k : ℕ} {v : List ℕ} (hk : k < 100 ^ (m + 1))
    (hv : v ∈ nodesAt m) : k :: v ∈ nodesAt (m + 1) := by
  simp only [nodesAt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨k, hk, v, hv, rfl⟩

lemma nil_mem_nodesUpTo (m : ℕ) : [] ∈ nodesUpTo m := by
  rw [mem_nodesUpTo_iff]
  exact ⟨0, Nat.zero_le m, by simp [nodesAt]⟩

noncomputable def stepTime (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m + 1 : ℤ))

def goodNode (m : ℕ) (p : ℝ × ℕ) : Prop :=
  p.1 ∈ Set.Ioo 0 (stepTime m) ∧ 100 ^ (m + 1) ≤ p.2

lemma measurableSet_goodNode (m : ℕ) : MeasurableSet {p : ℝ × ℕ | goodNode m p} :=
  (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ici.preimage measurable_snd)

noncomputable def champ : ℕ → (List ℕ → ℝ × ℕ) → Option (List ℕ)
  | 0, ω =>
      if goodNode 0 (ω []) then some [] else none
  | m + 1, ω =>
      match champ m ω with
      | none => none
      | some v =>
          if h : ∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω (k :: v)) then
            some (Nat.find h :: v)
          else none

lemma champ_mem_nodesAt {m : ℕ} {ω : List ℕ → ℝ × ℕ} {v : List ℕ}
    (h : champ m ω = some v) : v ∈ nodesAt m := by
  induction m generalizing v with
  | zero =>
    simp only [champ] at h
    split_ifs at h
    cases h
    simp [nodesAt]
  | succ m ih =>
    simp only [champ] at h
    cases hprev : champ m ω with
    | none => simp [hprev] at h
    | some v' =>
      simp only [hprev] at h
      split_ifs at h with hex
      cases h
      exact cons_mem_nodesAt_succ (Nat.find_spec hex).1 (ih hprev)

lemma champ_goodNode {m : ℕ} {ω : List ℕ → ℝ × ℕ} {v : List ℕ}
    (h : champ m ω = some v) : goodNode m (ω v) := by
  cases m with
  | zero =>
    simp only [champ] at h
    split_ifs at h with hg
    cases h
    exact hg
  | succ m =>
    simp only [champ] at h
    cases hprev : champ m ω with
    | none => simp [hprev] at h
    | some v' =>
      simp only [hprev] at h
      split_ifs at h with hex
      cases h
      exact (Nat.find_spec hex).2

lemma champ_isBorn {m : ℕ} {ω : List ℕ → ℝ × ℕ} {v : List ℕ}
    (h : champ m ω = some v) : isBorn ω v := by
  induction m generalizing v with
  | zero =>
    have hv := champ_mem_nodesAt h
    simp [nodesAt] at hv
    subst hv
    simp [isBorn]
  | succ m ih =>
    simp only [champ] at h
    cases hprev : champ m ω with
    | none => simp [hprev] at h
    | some v' =>
      simp only [hprev] at h
      split_ifs at h with hex
      cases h
      refine ⟨ih hprev, ?_⟩
      have hg := champ_goodNode hprev
      exact (Nat.find_spec hex).1.trans_le hg.2

lemma champ_birthTime {m : ℕ} {ω : List ℕ → ℝ × ℕ} {v : List ℕ}
    (h : champ m ω = some v) : birthTime ω v ≤ 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
  induction m generalizing v with
  | zero =>
    have hv := champ_mem_nodesAt h
    simp [nodesAt] at hv
    subst hv
    simp [birthTime]
  | succ m ih =>
    simp only [champ] at h
    cases hprev : champ m ω with
    | none => simp [hprev] at h
    | some v' =>
      simp only [hprev] at h
      split_ifs at h with hex
      cases h
      simp only [birthTime]
      have h1 := ih hprev
      have h2 := (champ_goodNode hprev).1.2
      simp only [stepTime] at h2
      have hpow : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
        rw [show -(m : ℤ) = -(m + 1 : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
        ring
      have hcast : (-((m + 1 : ℕ) : ℤ)) = -(m + 1 : ℤ) := by omega
      rw [hcast]
      linarith

lemma lt_hundred_pow_succ (m : ℕ) : m < 100 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc m + 1 < 100 ^ (m + 1) + 1 := Nat.succ_lt_succ ih
      _ ≤ 100 ^ (m + 1) * 100 := by
          have : 1 ≤ 100 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
      _ = 100 ^ (m + 2) := by ring

lemma champ_isSome_implies_card {m : ℕ} {ω : List ℕ → ℝ × ℕ}
    (h : (champ m ω).isSome) :
    (m : ℕ∞) < ({u : List ℕ | isBorn ω u ∧ birthTime ω u < 1}).encard := by
  cases hchamp : champ m ω with
  | none => simp [hchamp] at h
  | some v =>
    let F : Finset (List ℕ) := (Finset.range (100 ^ (m + 1))).image (· :: v)
    have hFsub : (F : Set (List ℕ)) ⊆ {u : List ℕ | isBorn ω u ∧ birthTime ω u < 1} := by
      intro u hu
      simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hu
      rcases hu with ⟨k, hk, rfl⟩
      have hb := champ_isBorn hchamp
      have hg := champ_goodNode hchamp
      have ht := champ_birthTime hchamp
      refine ⟨⟨hb, hk.trans_le hg.2⟩, ?_⟩
      simp only [birthTime]
      have h2 := hg.1.2
      simp only [stepTime] at h2
      have hpow : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
        rw [show -(m : ℤ) = -(m + 1 : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
        ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m + 1 : ℤ)) := zpow_pos (by norm_num) _
      linarith
    have hFcard : F.card = 100 ^ (m + 1) := by
      rw [Finset.card_image_of_injective _ (fun a b hab => (List.cons_eq_cons.mp hab).1),
        Finset.card_range]
    have hle : (F.card : ℕ∞) ≤ ({u : List ℕ | isBorn ω u ∧ birthTime ω u < 1}).encard := by
      simpa using Set.encard_le_encard hFsub
    rw [hFcard] at hle
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (lt_hundred_pow_succ m)) hle

lemma champ_congr {m : ℕ} {ω₁ ω₂ : List ℕ → ℝ × ℕ}
    (h : ∀ u ∈ nodesUpTo m, ω₁ u = ω₂ u) : champ m ω₁ = champ m ω₂ := by
  induction m with
  | zero =>
    have hnil := h [] (nil_mem_nodesUpTo 0)
    simp only [champ, hnil]
  | succ m ih =>
    have hprev : champ m ω₁ = champ m ω₂ :=
      ih fun u hu => h u (nodesUpTo_mono (Nat.le_succ m) hu)
    simp only [champ, hprev]
    cases hpm : champ m ω₂ with
    | none => rfl
    | some v =>
      dsimp only
      have hv : v ∈ nodesAt m := champ_mem_nodesAt hpm
      have heq : ∀ k < 100 ^ (m + 1), ω₁ (k :: v) = ω₂ (k :: v) := fun k hk =>
        h (k :: v) (by rw [nodesUpTo_succ]; exact Finset.mem_union_right _ (cons_mem_nodesAt_succ hk hv))
      have hex : (∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω₁ (k :: v))) ↔
          (∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω₂ (k :: v))) := by
        constructor <;> rintro ⟨k, hk, hg⟩ <;> exact ⟨k, hk, by rwa [heq k hk] at *⟩
      by_cases h1 : ∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω₁ (k :: v))
      · have h2 : ∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω₂ (k :: v)) := hex.mp h1
        rw [dif_pos h1, dif_pos h2]
        congr 2
        refine Nat.find_congr' ?_
        intro k
        constructor
        · rintro ⟨hk, hg⟩; exact ⟨hk, by rwa [← heq k hk]⟩
        · rintro ⟨hk, hg⟩; exact ⟨hk, by rwa [heq k hk]⟩
      · have h2 : ¬ ∃ k < 100 ^ (m + 1), goodNode (m + 1) (ω₂ (k :: v)) := fun hh => h1 (hex.mpr hh)
        rw [dif_neg h1, dif_neg h2]

def extend (S : Finset (List ℕ)) (x : S → ℝ × ℕ) : List ℕ → ℝ × ℕ :=
  fun u => if h : u ∈ S then x ⟨u, h⟩ else (0, 0)

def goodFin (m : ℕ) : Set (nodesUpTo m → ℝ × ℕ) :=
  {x | (champ m (extend (nodesUpTo m) x)).isSome}

lemma goodSet_eq_cylinder (m : ℕ) :
    {ω : List ℕ → ℝ × ℕ | (champ m ω).isSome} = MeasureTheory.cylinder (nodesUpTo m) (goodFin m) := by
  ext ω
  simp only [Set.mem_setOf_eq, MeasureTheory.mem_cylinder, goodFin]
  have hcongr : champ m (extend (nodesUpTo m) ((nodesUpTo m).restrict ω)) =
      champ m ω := by
    refine champ_congr fun u hu => ?_
    simp [extend, hu]
  rw [hcongr]

def res (m : ℕ) (x : nodesUpTo (m + 1) → ℝ × ℕ) : nodesUpTo m → ℝ × ℕ :=
  fun u => x ⟨u.1, nodesUpTo_mono (Nat.le_succ m) u.2⟩

lemma measurable_res (m : ℕ) : Measurable (res m) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurableSet_champ_eq (m : ℕ) (v : List ℕ) :
    MeasurableSet {x : nodesUpTo m → ℝ × ℕ | champ m (extend (nodesUpTo m) x) = some v} := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v = []
    · subst hv
      have heq : {x : nodesUpTo 0 → ℝ × ℕ | champ 0 (extend (nodesUpTo 0) x) = some []} =
          (fun x => x ⟨[], nil_mem_nodesUpTo 0⟩) ⁻¹' {p | goodNode 0 p} := by
        ext x
        simp [champ, extend, nil_mem_nodesUpTo]
      rw [heq]
      exact (measurableSet_goodNode 0).preimage (measurable_pi_apply _)
    · have heq : {x : nodesUpTo 0 → ℝ × ℕ | champ 0 (extend (nodesUpTo 0) x) = some v} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hv (by simpa [nodesAt] using champ_mem_nodesAt h)
      rw [heq]
      exact MeasurableSet.empty
  | succ m ih =>
    cases v with
    | nil =>
      have heq : {x : nodesUpTo (m + 1) → ℝ × ℕ | champ (m + 1) (extend (nodesUpTo (m + 1)) x) = some []} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hl := length_eq_of_mem_nodesAt (champ_mem_nodesAt h)
        simp at hl
      rw [heq]
      exact MeasurableSet.empty
    | cons k v' =>
      by_cases hmem : k < 100 ^ (m + 1) ∧ v' ∈ nodesAt m
      · rcases hmem with ⟨hk, hv'⟩
        have hcongr : ∀ x : nodesUpTo (m + 1) → ℝ × ℕ,
            champ m (extend (nodesUpTo (m + 1)) x) = champ m (extend (nodesUpTo m) (res m x)) := by
          intro x
          refine champ_congr fun u hu => ?_
          simp [extend, res, hu, nodesUpTo_mono (Nat.le_succ m) hu]
        have hnode : ∀ j < 100 ^ (m + 1), j :: v' ∈ nodesUpTo (m + 1) := fun j hj => by
          rw [nodesUpTo_succ]
          exact Finset.mem_union_right _ (cons_mem_nodesAt_succ hj hv')
        have heq : {x : nodesUpTo (m + 1) → ℝ × ℕ | champ (m + 1) (extend (nodesUpTo (m + 1)) x) = some (k :: v')} =
            (res m ⁻¹' {y | champ m (extend (nodesUpTo m) y) = some v'}) ∩
              ((fun x => x ⟨k :: v', hnode k hk⟩) ⁻¹' {p | goodNode (m + 1) p}) ∩
              ⋂ j : Fin k,
                (fun x => x ⟨(j : ℕ) :: v', hnode j (j.isLt.trans hk)⟩) ⁻¹' {p | ¬ goodNode (m + 1) p} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
          simp only [champ, hcongr x]
          have hext : ∀ j (hj : j < 100 ^ (m + 1)),
              extend (nodesUpTo (m + 1)) x (j :: v') = x ⟨j :: v', hnode j hj⟩ := fun j hj => by
            simp [extend, hnode j hj]
          constructor
          · intro h
            cases hprev : champ m (extend (nodesUpTo m) (res m x)) with
            | none => simp [hprev] at h
            | some w =>
              simp only [hprev] at h
              split_ifs at h with hex
              cases h
              have hspec := Nat.find_spec hex
              refine ⟨⟨rfl, by simpa [hext (Nat.find hex) hspec.1] using hspec.2⟩, fun j => ?_⟩
              have hmin := Nat.find_min hex j.isLt
              intro hg
              apply hmin
              refine ⟨j.isLt.trans hk, ?_⟩
              simpa [hext j (j.isLt.trans hk)] using hg
          · rintro ⟨⟨hprev, hgood⟩, hbad⟩
            simp only [hprev]
            have hex : ∃ j < 100 ^ (m + 1),
                goodNode (m + 1) (extend (nodesUpTo (m + 1)) x (j :: v')) :=
              ⟨k, hk, by simpa [hext k hk] using hgood⟩
            rw [dif_pos hex]
            have hfind : Nat.find hex = k := by
              refine le_antisymm (Nat.find_min' hex ⟨hk, by simpa [hext k hk] using hgood⟩) ?_
              by_contra hlt
              have hlt' : Nat.find hex < k := lt_of_not_ge hlt
              have hspec := Nat.find_spec hex
              exact hbad ⟨Nat.find hex, hlt'⟩ (by simpa [hext _ hspec.1] using hspec.2)
            simp [hfind]
        rw [heq]
        refine (((ih v').preimage (measurable_res m)).inter
          ((measurableSet_goodNode (m + 1)).preimage (measurable_pi_apply _))).inter ?_
        exact MeasurableSet.iInter fun _ =>
          (measurableSet_goodNode (m + 1)).compl.preimage (measurable_pi_apply _)
      · have heq : {x : nodesUpTo (m + 1) → ℝ × ℕ | champ (m + 1) (extend (nodesUpTo (m + 1)) x) = some (k :: v')} = ∅ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have hkv := champ_mem_nodesAt h
          simp only [nodesAt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hkv
          rcases hkv with ⟨j, hj, w, hw, heqw⟩
          cases heqw
          exact hmem ⟨hj, hw⟩
        rw [heq]
        exact MeasurableSet.empty

lemma measurableSet_goodFin (m : ℕ) : MeasurableSet (goodFin m) := by
  have heq : goodFin m = ⋃ v ∈ nodesAt m, {x | champ m (extend (nodesUpTo m) x) = some v} := by
    ext x
    simp only [goodFin, Set.mem_setOf_eq, Set.mem_iUnion, Option.isSome_iff_exists]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, champ_mem_nodesAt hv, hv⟩
    · rintro ⟨v, _, hv⟩
      exact ⟨v, hv⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun v _ => measurableSet_champ_eq m v

end TreeChamp

lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have ha_i0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have ha_i1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    nlinarith

lemma geom_four_sum_bound (M : ℕ) :
    ∑ r ∈ Finset.range M, (4 : ℝ) / 25 ^ (r + 1) ≤ 1 / 6 := by
  have hsum : ∀ k, ∑ r ∈ Finset.range k, (1 / 25 : ℝ) ^ r ≤ 25 / 24 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ']
      rw [← Finset.mul_sum]
      linarith
  calc ∑ r ∈ Finset.range M, (4 : ℝ) / 25 ^ (r + 1)
      = (4 / 25 : ℝ) * ∑ r ∈ Finset.range M, (1 / 25 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ']
        simp only [one_div, inv_pow]
        ring
    _ ≤ (4 / 25 : ℝ) * (25 / 24) := by gcongr; exact hsum M
    _ = 1 / 6 := by norm_num

lemma goodFin_step_bound (n m : ℕ) (hm : m + 1 ≤ n) :
    let μ := expMeasure.prod (L_pmf n).toMeasure
    ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (m + 1)) * (Measure.pi fun _ : nodesUpTo m => μ) (goodFin m) ≤
      (Measure.pi fun _ : nodesUpTo (m + 1) => μ) (goodFin (m + 1)) := by
  intro μ
  have : IsProbabilityMeasure expMeasure := isProbabilityMeasure_expMeasure
  have : IsProbabilityMeasure μ := MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _
  let q : ℝ≥0∞ := μ {p | goodNode (m + 1) p}
  have hq_ge : ENNReal.ofReal (1 / (4 : ℝ) ^ (m + 2)) ≤ q := by
    have hset : {p : ℝ × ℕ | goodNode (m + 1) p} =
        Set.Ioo 0 (stepTime (m + 1)) ×ˢ Set.Ici (100 ^ (m + 2)) := by
      ext p; simp [goodNode]
    rw [show q = μ {p | goodNode (m + 1) p} from rfl, hset, Measure.prod_prod]
    have ht0 : 0 < stepTime (m + 1) := by
      simp only [stepTime]
      exact zpow_pos (by norm_num) _
    have ht1 : stepTime (m + 1) ≤ 1 := by
      simp only [stepTime]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hexp_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) ≤ expMeasure (Set.Ioo 0 (stepTime (m + 1))) := by
      have h1 := expMeasure_Ioo_ge ht0 ht1
      have hdiv : stepTime (m + 1) / 2 = (1 / 2 : ℝ) ^ (m + 3) := by
        simp only [stepTime]
        rw [show -(↑(m + 1) + 1 : ℤ) = -((m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          one_div, inv_pow, show m + 3 = m + 2 + 1 by omega, pow_succ]
        ring
      rwa [hdiv] at h1
    have hL_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) ≤ (L_pmf n).toMeasure (Set.Ici (100 ^ (m + 2))) := by
      have h := L_pmf_ge_pow n (m + 1) hm
      have hpow : (1 / 2 : ℝ≥0∞) ^ (m + 1) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hpow] at h
      simpa only [show m + 1 + 1 = m + 2 by omega] using h
    calc ENNReal.ofReal (1 / (4 : ℝ) ^ (m + 2))
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (m + 1)) := by
          congr 1
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, show (m + 3 : ℕ) = (m + 2) + 1 by omega,
            pow_succ]
          simp only [one_div, inv_pow]
          ring
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ expMeasure (Set.Ioo 0 (stepTime (m + 1))) * (L_pmf n).toMeasure (Set.Ici (100 ^ (m + 2))) :=
          mul_le_mul' hexp_ge hL_ge
  have hq_le_one : q ≤ 1 := prob_le_one
  have h1mq : (1 - q) ^ (100 ^ (m + 1)) ≤ ENNReal.ofReal (4 / (25 : ℝ) ^ (m + 1)) := by
    let qr : ℝ := q.toReal
    have hqr_nn : 0 ≤ qr := ENNReal.toReal_nonneg
    have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le_one
    have hqr_ge : 1 / (4 : ℝ) ^ (m + 2) ≤ qr := by
      have := ENNReal.toReal_mono hq_ne_top hq_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hqr_pos : 0 < qr := lt_of_lt_of_le (by positivity) hqr_ge
    have hqr_le1 : qr ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq_le_one)
    have h1mq_eq : (1 - q) ^ (100 ^ (m + 1)) = ENNReal.ofReal ((1 - qr) ^ (100 ^ (m + 1))) := by
      have hsub : 1 - q = ENNReal.ofReal (1 - qr) := by
        rw [ENNReal.ofReal_sub _ hqr_nn, ENNReal.ofReal_one, ENNReal.ofReal_toReal hq_ne_top]
      rw [hsub, ENNReal.ofReal_pow (by linarith)]
    rw [h1mq_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbern : 1 + (100 ^ (m + 1) : ℝ) * qr ≤ (1 + qr) ^ (100 ^ (m + 1)) := by
      simpa [mul_comm] using one_add_mul_le_pow (by linarith) (100 ^ (m + 1))
    have hstep1 : 1 - qr ≤ (1 + qr)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    calc (1 - qr) ^ (100 ^ (m + 1))
        ≤ ((1 + qr)⁻¹) ^ (100 ^ (m + 1)) := pow_le_pow_left₀ (by linarith) hstep1 _
      _ = ((1 + qr) ^ (100 ^ (m + 1)))⁻¹ := inv_pow _ _
      _ ≤ (1 + (100 ^ (m + 1) : ℝ) * qr)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hbern
      _ ≤ ((100 ^ (m + 1) : ℝ) * qr)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      _ ≤ ((100 ^ (m + 1) : ℝ) * (1 / (4 : ℝ) ^ (m + 2)))⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)
      _ = 4 / (25 : ℝ) ^ (m + 1) := by
          rw [show (100 : ℝ) = 4 * 25 by norm_num, mul_pow, show (m + 2 : ℕ) = (m + 1) + 1 by omega,
            pow_succ]
          field_simp
          rw [show m + 1 + 1 = m + 2 by omega, pow_add]
  have h1m_ge : ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (m + 1)) ≤ 1 - (1 - q) ^ (100 ^ (m + 1)) := by
    have hsub_le : 1 - ENNReal.ofReal (4 / (25 : ℝ) ^ (m + 1)) ≤ 1 - (1 - q) ^ (100 ^ (m + 1)) :=
      tsub_le_tsub_left h1mq 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)] at hsub_le
    simpa only [ENNReal.ofReal_one] using hsub_le
  -- Split `nodesUpTo (m + 1)` into `nodesUpTo m` and `nodesUpTo (m + 1) \ nodesUpTo m`
  let p : nodesUpTo (m + 1) → Prop := fun u => u.1 ∈ nodesUpTo m
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : nodesUpTo (m + 1) => ℝ × ℕ) p
  let e_prev : {u : nodesUpTo (m + 1) // p u} ≃ nodesUpTo m :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun u => ⟨⟨u.1, nodesUpTo_mono (Nat.le_succ m) u.2⟩, u.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let e_cong := MeasurableEquiv.piCongrLeft (fun _ : nodesUpTo m => ℝ × ℕ) e_prev
  have hmp1 : MeasurePreserving e_split
      (Measure.pi fun _ : nodesUpTo (m + 1) => μ)
      ((Measure.pi fun _ : {u : nodesUpTo (m + 1) // p u} => μ).prod
        (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : nodesUpTo (m + 1) => μ) p
  have hmp2 : MeasurePreserving e_cong
      (Measure.pi fun _ : {u : nodesUpTo (m + 1) // p u} => μ)
      (Measure.pi fun _ : nodesUpTo m => μ) :=
    measurePreserving_piCongrLeft (fun _ : nodesUpTo m => μ) e_prev
  let Φ : (nodesUpTo (m + 1) → ℝ × ℕ) ≃ᵐ
      (nodesUpTo m → ℝ × ℕ) × ({u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ) :=
    e_split.trans (e_cong.prodCongr (MeasurableEquiv.refl _))
  have hΦ_mp : MeasurePreserving Φ
      (Measure.pi fun _ : nodesUpTo (m + 1) => μ)
      ((Measure.pi fun _ : nodesUpTo m => μ).prod
        (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ)) :=
    (hmp2.prod (MeasurePreserving.id _)).comp hmp1
  let S := Φ.symm ⁻¹' goodFin (m + 1)
  have hS_meas : MeasurableSet S := (measurableSet_goodFin (m + 1)).preimage Φ.symm.measurable
  have hmeas_eq : (Measure.pi fun _ : nodesUpTo (m + 1) => μ) (goodFin (m + 1)) =
      ((Measure.pi fun _ : nodesUpTo m => μ).prod
        (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ)) S := by
    rw [← hΦ_mp.measure_preimage hS_meas.nullMeasurableSet]
    congr 1
    ext x
    simp [S, Φ]
  rw [hmeas_eq, Measure.prod_apply hS_meas]
  have h_inner : ∀ y ∈ goodFin m,
      1 - (1 - q) ^ (100 ^ (m + 1)) ≤
        (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) (Prod.mk y ⁻¹' S) := by
    intro y hy
    simp only [goodFin, Set.mem_setOf_eq, Option.isSome_iff_exists] at hy
    rcases hy with ⟨v, hv⟩
    have hv_at : v ∈ nodesAt m := champ_mem_nodesAt hv
    have hsub_mem : ∀ k < 100 ^ (m + 1), k :: v ∈ nodesUpTo (m + 1) ∧ k :: v ∉ nodesUpTo m := by
      intro k hk
      have h1 := cons_mem_nodesAt_succ hk hv_at
      refine ⟨by rw [nodesUpTo_succ]; exact Finset.mem_union_right _ h1, ?_⟩
      exact Finset.disjoint_right.mp (disjoint_nodesUpTo_nodesAt m) h1
    let hit (z : {u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ) : Prop :=
      ∃ k : ℕ, ∃ hk : k < 100 ^ (m + 1),
        goodNode (m + 1) (z ⟨⟨k :: v, (hsub_mem k hk).1⟩, (hsub_mem k hk).2⟩)
    have hΦ_prev : ∀ (z : {u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ)
        (u : List ℕ) (hu : u ∈ nodesUpTo m),
        Φ.symm (y, z) ⟨u, nodesUpTo_mono (Nat.le_succ m) hu⟩ = y ⟨u, hu⟩ := by
      intro z u hu
      change (if h : p ⟨u, nodesUpTo_mono (Nat.le_succ m) hu⟩ then
          (e_cong.symm y) ⟨⟨u, nodesUpTo_mono (Nat.le_succ m) hu⟩, h⟩ else
          z ⟨⟨u, nodesUpTo_mono (Nat.le_succ m) hu⟩, h⟩) = y ⟨u, hu⟩
      rw [dif_pos (show p ⟨u, nodesUpTo_mono (Nat.le_succ m) hu⟩ from hu)]
      exact congr_arg (fun f => f ⟨u, hu⟩) (e_cong.apply_symm_apply y)
    have hΦ_curr : ∀ (z : {u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ)
        (u : List ℕ) (hu1 : u ∈ nodesUpTo (m + 1)) (hu2 : u ∉ nodesUpTo m),
        Φ.symm (y, z) ⟨u, hu1⟩ = z ⟨⟨u, hu1⟩, hu2⟩ := by
      intro z u hu1 hu2
      change (if h : p ⟨u, hu1⟩ then
          (e_cong.symm y) ⟨⟨u, hu1⟩, h⟩ else z ⟨⟨u, hu1⟩, h⟩) = z ⟨⟨u, hu1⟩, hu2⟩
      rw [dif_neg (show ¬ p ⟨u, hu1⟩ from hu2)]
    have hit_sub : {z | hit z} ⊆ Prod.mk y ⁻¹' S := by
      intro z hz
      simp only [Set.mem_preimage, S, Set.mem_setOf_eq, goodFin]
      have hcongr : champ m (extend (nodesUpTo (m + 1)) (Φ.symm (y, z))) =
          champ m (extend (nodesUpTo m) y) := by
        refine champ_congr fun u hu => ?_
        simp only [extend, hu, nodesUpTo_mono (Nat.le_succ m) hu, ↓reduceDIte]
        exact hΦ_prev z u hu
      simp only [champ, hcongr, hv]
      have hex : ∃ k < 100 ^ (m + 1),
          goodNode (m + 1) (extend (nodesUpTo (m + 1)) (Φ.symm (y, z)) (k :: v)) := by
        rcases hz with ⟨k, hk, hgood⟩
        refine ⟨k, hk, ?_⟩
        have hmem := hsub_mem k hk
        simp only [extend, hmem.1, ↓reduceDIte, hΦ_curr z (k :: v) hmem.1 hmem.2]
        exact hgood
      simp only [dif_pos hex, Option.isSome_some]
    have hcompl_eq : {z | hit z}ᶜ = Set.univ.pi (fun u : {u : nodesUpTo (m + 1) // ¬ p u} =>
        if ∃ k < 100 ^ (m + 1), u.1.1 = k :: v then {w | ¬ goodNode (m + 1) w} else Set.univ) := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, hit, not_exists, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      constructor
      · intro hz u
        split_ifs with hu
        · rcases hu with ⟨k, hk, heq⟩
          have hmem := hsub_mem k hk
          have hu_eq : u = ⟨⟨k :: v, hmem.1⟩, hmem.2⟩ := Subtype.ext (Subtype.ext heq)
          rw [hu_eq]
          exact hz k hk
        · trivial
      · intro hz k hk
        have hmem := hsub_mem k hk
        have hif : (∃ j < 100 ^ (m + 1), k :: v = j :: v) := ⟨k, hk, rfl⟩
        have hz' := hz ⟨⟨k :: v, hmem.1⟩, hmem.2⟩
        simpa [hif, hk] using hz'
    have hcompl_meas : (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) {z | hit z}ᶜ =
        (1 - q) ^ (100 ^ (m + 1)) := by
      classical
      rw [hcompl_eq, Measure.pi_pi]
      have hnot_q : μ {w | ¬ goodNode (m + 1) w} = 1 - q := by
        rw [show {w | ¬ goodNode (m + 1) w} = {w | goodNode (m + 1) w}ᶜ from rfl,
          measure_compl (measurableSet_goodNode (m + 1)) (measure_ne_top μ _), measure_univ]
      have hinj : Function.Injective (fun k : Fin (100 ^ (m + 1)) =>
          (⟨⟨k.1 :: v, (hsub_mem k.1 k.2).1⟩, (hsub_mem k.1 k.2).2⟩ :
            {u : nodesUpTo (m + 1) // ¬ p u})) := by
        intro a b hab
        ext
        exact (List.cons_eq_cons.mp (congrArg (fun x => x.1.1) hab)).1
      let img : Finset {u : nodesUpTo (m + 1) // ¬ p u} :=
        Finset.univ.image fun k : Fin (100 ^ (m + 1)) =>
          ⟨⟨k.1 :: v, (hsub_mem k.1 k.2).1⟩, (hsub_mem k.1 k.2).2⟩
      have hcard : img.card = 100 ^ (m + 1) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.prod_mul_prod_compl img]
      have hprod1 : ∏ u ∈ img, μ (if ∃ k < 100 ^ (m + 1), u.1.1 = k :: v then
          {w | ¬ goodNode (m + 1) w} else Set.univ) = (1 - q) ^ (100 ^ (m + 1)) := by
        calc ∏ u ∈ img, μ (if ∃ k < 100 ^ (m + 1), u.1.1 = k :: v then
              {w | ¬ goodNode (m + 1) w} else Set.univ)
            = ∏ _ ∈ img, (1 - q) := by
              refine Finset.prod_congr rfl fun u hu => ?_
              simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hu
              rcases hu with ⟨k, rfl⟩
              have hif : ∃ j < 100 ^ (m + 1), k.1 :: v = j :: v := ⟨k.1, k.2, rfl⟩
              rw [if_pos hif, hnot_q]
          _ = (1 - q) ^ img.card := Finset.prod_const _
          _ = (1 - q) ^ (100 ^ (m + 1)) := by rw [hcard]
      have hprod2 : ∏ u ∈ imgᶜ, μ (if ∃ k < 100 ^ (m + 1), u.1.1 = k :: v then
          {w | ¬ goodNode (m + 1) w} else Set.univ) = 1 := by
        refine Finset.prod_eq_one fun u hu => ?_
        have hnot : ¬ ∃ k < 100 ^ (m + 1), u.1.1 = k :: v := by
          rintro ⟨k, hk, heq⟩
          apply Finset.mem_compl.mp hu
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨k, hk⟩, Subtype.ext (Subtype.ext heq.symm)⟩
        rw [if_neg hnot, measure_univ]
      rw [hprod1, hprod2, mul_one]
    have hhit_meas : (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) {z | hit z} =
        1 - (1 - q) ^ (100 ^ (m + 1)) := by
      have hm : MeasurableSet {z : {u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ | hit z} := by
        have : {z : {u : nodesUpTo (m + 1) // ¬ p u} → ℝ × ℕ | hit z} =
            ⋃ k : Fin (100 ^ (m + 1)),
              (fun z => z ⟨⟨k.1 :: v, (hsub_mem k.1 k.2).1⟩, (hsub_mem k.1 k.2).2⟩) ⁻¹'
                {w | goodNode (m + 1) w} := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, hit]
          exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩⟩
        rw [this]
        exact MeasurableSet.iUnion fun k =>
          (measurableSet_goodNode (m + 1)).preimage (measurable_pi_apply _)
      have : IsProbabilityMeasure (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) :=
        Measure.pi.instIsProbabilityMeasure _
      have hcomp := measure_compl hm
        (measure_ne_top (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) {z | hit z})
      rw [measure_univ] at hcomp
      rw [← hcompl_meas, hcomp, ENNReal.sub_sub_cancel ENNReal.one_ne_top
        (prob_le_one (μ := Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ))]
    calc 1 - (1 - q) ^ (100 ^ (m + 1))
        = (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) {z | hit z} := hhit_meas.symm
      _ ≤ (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) (Prod.mk y ⁻¹' S) :=
          measure_mono hit_sub
  have hfin_set : ∫⁻ _ in goodFin m, (1 - (1 - q) ^ (100 ^ (m + 1)))
      ∂(Measure.pi fun _ : nodesUpTo m => μ) ≤
      ∫⁻ y, (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) (Prod.mk y ⁻¹' S)
        ∂(Measure.pi fun _ : nodesUpTo m => μ) := by
    calc ∫⁻ _ in goodFin m, (1 - (1 - q) ^ (100 ^ (m + 1)))
          ∂(Measure.pi fun _ : nodesUpTo m => μ)
        ≤ ∫⁻ y in goodFin m,
            (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) (Prod.mk y ⁻¹' S)
            ∂(Measure.pi fun _ : nodesUpTo m => μ) :=
          setLIntegral_mono' (measurableSet_goodFin m) h_inner
      _ ≤ ∫⁻ y,
            (Measure.pi fun _ : {u : nodesUpTo (m + 1) // ¬ p u} => μ) (Prod.mk y ⁻¹' S)
            ∂(Measure.pi fun _ : nodesUpTo m => μ) :=
          setLIntegral_le_lintegral _ _
  simp only [setLIntegral_const] at hfin_set
  calc ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (m + 1)) * (Measure.pi fun _ : nodesUpTo m => μ) (goodFin m)
      ≤ (1 - (1 - q) ^ (100 ^ (m + 1))) * (Measure.pi fun _ : nodesUpTo m => μ) (goodFin m) :=
        mul_le_mul_of_nonneg_right h1m_ge bot_le
    _ ≤ _ := hfin_set

lemma goodFin_bound (n M : ℕ) (hM : M ≤ n) :
    let μ := expMeasure.prod (L_pmf n).toMeasure
    ENNReal.ofReal (5 / 18 : ℝ) ≤ (Measure.pi fun _ : nodesUpTo M => μ) (goodFin M) := by
  intro μ
  have : IsProbabilityMeasure expMeasure := isProbabilityMeasure_expMeasure
  have hprod : ∀ k ≤ n,
      (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (∏ r ∈ Finset.range k, (1 - 4 / (25 : ℝ) ^ (r + 1))) ≤
        (Measure.pi fun _ : nodesUpTo k => μ) (goodFin k) := by
    intro k hk
    induction k with
    | zero =>
      classical
      simp only [Finset.range_zero, Finset.prod_empty, ENNReal.ofReal_one, mul_one]
      let e0 : (nodesUpTo 0 → ℝ × ℕ) ≃ᵐ ℝ × ℕ :=
        { toFun := fun x => x ⟨[], nil_mem_nodesUpTo 0⟩
          invFun := fun p _ => p
          left_inv := fun x => by
            funext ⟨u, hu⟩
            have hu0 : u = [] := by
              rw [mem_nodesUpTo_iff] at hu
              rcases hu with ⟨r, hr, hur⟩
              have hr0 : r = 0 := Nat.le_zero.mp hr
              subst hr0
              simpa [nodesAt] using hur
            have hsub : (⟨u, hu⟩ : nodesUpTo 0) = ⟨[], nil_mem_nodesUpTo 0⟩ := Subtype.ext hu0
            rw [hsub]
          right_inv := fun _ => rfl
          measurable_toFun := measurable_pi_apply _
          measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id }
      have heq0 : goodFin 0 = e0 ⁻¹' {p | goodNode 0 p} := by
        ext x
        simp [goodFin, champ, extend, nil_mem_nodesUpTo, e0]
      have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : nodesUpTo 0 => μ) μ := by
        refine ⟨e0.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply e0.measurable hs]
        have hpre : e0 ⁻¹' s = Set.univ.pi (fun _ => s) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e0]
          constructor
          · intro hx ⟨u, hu⟩
            have hu0 : u = [] := by
              rw [mem_nodesUpTo_iff] at hu
              rcases hu with ⟨r, hr, hur⟩
              have hr0 : r = 0 := Nat.le_zero.mp hr
              subst hr0
              simpa [nodesAt] using hur
            have hsub : (⟨u, hu⟩ : nodesUpTo 0) = ⟨[], nil_mem_nodesUpTo 0⟩ := Subtype.ext hu0
            rw [hsub]; exact hx
          · intro hx; exact hx ⟨[], nil_mem_nodesUpTo 0⟩
        rw [hpre, Measure.pi_pi, Finset.prod_const]
        have hcard : Fintype.card (nodesUpTo 0) = 1 := by
          have : nodesUpTo 0 = {[]} := by ext u; simp [nodesUpTo, nodesAt]
          simp [this]
        rw [Finset.card_univ, hcard, pow_one]
      rw [heq0, hmp0.measure_preimage (measurableSet_goodNode 0).nullMeasurableSet]
      have hset : {p : ℝ × ℕ | goodNode 0 p} = Set.Ioo 0 (1 / 2 : ℝ) ×ˢ Set.Ici 100 := by
        ext p; simp [goodNode, stepTime]
      rw [hset, Measure.prod_prod]
      have hL0 : (L_pmf n).toMeasure (Set.Ici 100) = 1 := by
        have hle := L_pmf_ge_pow n 0 (Nat.zero_le n)
        simp only [pow_zero, zero_add, pow_one] at hle
        exact le_antisymm prob_le_one hle
      rw [hL0, mul_one]
      exact expMeasure_Ioo_half_ge
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have ihk := ih hk'
      have hstep := goodFin_step_bound n k hk
      have hfac_nn : 0 ≤ 1 - 4 / (25 : ℝ) ^ (k + 1) := by
        have : (4 : ℝ) / 25 ^ (k + 1) ≤ 1 := by
          have hpow : (25 : ℝ) ^ 1 ≤ 25 ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
          exact div_le_one_of_le₀ (by linarith [show (25 : ℝ) ^ 1 = 25 by norm_num]) (by positivity)
        linarith
      calc (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (∏ r ∈ Finset.range (k + 1), (1 - 4 / (25 : ℝ) ^ (r + 1)))
          = (1 / 3 : ℝ≥0∞) * (ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (k + 1)) *
              ENNReal.ofReal (∏ r ∈ Finset.range k, (1 - 4 / (25 : ℝ) ^ (r + 1)))) := by
            rw [Finset.prod_range_succ, mul_comm (∏ _ ∈ _, _), ENNReal.ofReal_mul hfac_nn]
        _ = ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (k + 1)) *
              ((1 / 3 : ℝ≥0∞) * ENNReal.ofReal (∏ r ∈ Finset.range k, (1 - 4 / (25 : ℝ) ^ (r + 1)))) := by
            ring
        _ ≤ ENNReal.ofReal (1 - 4 / (25 : ℝ) ^ (k + 1)) *
              (Measure.pi fun _ : nodesUpTo k => μ) (goodFin k) :=
            mul_le_mul_of_nonneg_left ihk bot_le
        _ ≤ _ := hstep
  have hgeom : 5 / 6 ≤ ∏ r ∈ Finset.range M, (1 - 4 / (25 : ℝ) ^ (r + 1)) := by
    have h1 := one_sub_sum_le_prod (Finset.range M) (fun r => (4 : ℝ) / 25 ^ (r + 1))
      (fun r _ => by positivity)
      (fun r _ => by
        have : (25 : ℝ) ^ 1 ≤ 25 ^ (r + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_pos r)
        exact div_le_one_of_le₀ (by linarith [show (25 : ℝ) ^ 1 = 25 by norm_num]) (by positivity))
    linarith [geom_four_sum_bound M]
  have h518 : ENNReal.ofReal (5 / 18 : ℝ) ≤
      (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (∏ r ∈ Finset.range M, (1 - 4 / (25 : ℝ) ^ (r + 1))) := by
    have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h13, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  exact h518.trans (hprod M hM)

end OMA.P_mo_499037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499037.main) := by
  intro hmain
  have : MeasureTheory.IsProbabilityMeasure OMA.P_mo_499037.expMeasure :=
    OMA.P_mo_499037.isProbabilityMeasure_expMeasure
  have hlim := hmain OMA.P_mo_499037.expMeasure
    OMA.P_mo_499037.hasDensityOnPos_expMeasure
    OMA.P_mo_499037.L_pmf
    OMA.P_mo_499037.tendsto_limsup_L_pmf
    1 zero_lt_one
  have hge : ∀ j : ℕ, (5 / 18 : ℝ) ≤
      Filter.limsup (fun n => OMA.S_mo_499037.tailProbZ OMA.P_mo_499037.expMeasure
        (OMA.P_mo_499037.L_pmf n) 1 j) Filter.atTop := by
    intro j
    have hprob : ∀ n, MeasureTheory.IsProbabilityMeasure
        (OMA.S_mo_499037.treeMeasure OMA.P_mo_499037.expMeasure (OMA.P_mo_499037.L_pmf n)) := by
      intro n
      refine ⟨?_⟩
      have h0 := MeasureTheory.Measure.infinitePi_pi
        (fun _ : List ℕ => OMA.P_mo_499037.expMeasure.prod (OMA.P_mo_499037.L_pmf n).toMeasure)
        (s := (∅ : Finset (List ℕ))) (t := fun _ => Set.univ) (fun _ h => by simp at h)
      rw [OMA.S_mo_499037.treeMeasure]
      simpa using h0
    have hne : {a : ℝ | ∀ᶠ n in Filter.atTop,
        OMA.S_mo_499037.tailProbZ OMA.P_mo_499037.expMeasure
          (OMA.P_mo_499037.L_pmf n) 1 j ≤ a}.Nonempty := by
      refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
      have := hprob n
      dsimp only [OMA.S_mo_499037.tailProbZ]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (MeasureTheory.prob_le_one :
        OMA.S_mo_499037.treeMeasure OMA.P_mo_499037.expMeasure (OMA.P_mo_499037.L_pmf n)
          {ω | (j : ℕ∞) < ({u : List ℕ | OMA.S_mo_499037.isBorn ω u ∧
            OMA.S_mo_499037.birthTime ω u < 1}).encard} ≤ 1)
    have hev : ∀ᶠ n in Filter.atTop, (5 / 18 : ℝ) ≤
        OMA.S_mo_499037.tailProbZ OMA.P_mo_499037.expMeasure
          (OMA.P_mo_499037.L_pmf n) 1 j := by
      rw [Filter.eventually_atTop]
      refine ⟨j, fun n hn => ?_⟩
      have := hprob n
      rw [OMA.S_mo_499037.tailProbZ]
      have hsub : {ω : List ℕ → ℝ × ℕ | (OMA.P_mo_499037.champ j ω).isSome} ⊆
          {ω | (j : ℕ∞) < ({u : List ℕ | OMA.S_mo_499037.isBorn ω u ∧
            OMA.S_mo_499037.birthTime ω u < 1}).encard} :=
        fun _ hω => OMA.P_mo_499037.champ_isSome_implies_card hω
      have hmeas_ge : ENNReal.ofReal (5 / 18 : ℝ) ≤
          OMA.S_mo_499037.treeMeasure OMA.P_mo_499037.expMeasure (OMA.P_mo_499037.L_pmf n)
            {ω | (OMA.P_mo_499037.champ j ω).isSome} := by
        rw [OMA.P_mo_499037.goodSet_eq_cylinder, OMA.S_mo_499037.treeMeasure,
          MeasureTheory.Measure.infinitePi_cylinder _ (OMA.P_mo_499037.measurableSet_goodFin j)]
        exact OMA.P_mo_499037.goodFin_bound n j hn
      have hmeas_le := hmeas_ge.trans (MeasureTheory.measure_mono hsub)
      have hreal := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmeas_le
      rwa [ENNReal.toReal_ofReal (by norm_num)] at hreal
    rw [Filter.limsup_eq]
    exact le_csInf hne fun b hb => by
      obtain ⟨n, hn1, hn2⟩ := (hev.and hb).exists
      exact hn1.trans hn2
  have hge0 : (5 / 18 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
  norm_num at hge0
