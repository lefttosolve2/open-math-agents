import OMAStatements.S_oeis_a398064

open Filter Topology Finset BigOperators OMA.S_oeis_a398064

namespace OMA.S_oeis_a398064_proof

/-! ### Section 1: Generalized binomial identities and natural number case -/

lemma gbinom_zero (x : ℝ) : gbinom x 0 = 1 := by
  simp [gbinom]

lemma gbinom_eq_prod (x : ℝ) (k : ℕ) :
    gbinom x k = (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (Nat.factorial k : ℝ) := by
  rw [gbinom, descPochhammer_eval_eq_prod_range]

lemma gbinom_succ (x : ℝ) (k : ℕ) :
    gbinom x (k + 1) = gbinom x k * (x - (k : ℝ)) / ((k : ℝ) + 1) := by
  rw [gbinom_eq_prod, gbinom_eq_prod, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  field_simp

lemma gbinom_absorb (x : ℝ) (k : ℕ) :
    (x + 1) * gbinom x k = ((k : ℝ) + 1) * gbinom (x + 1) (k + 1) := by
  rw [gbinom_eq_prod, gbinom_eq_prod, Finset.prod_range_succ', Nat.factorial_succ]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  field_simp

lemma gbinom_pascal (x : ℝ) (k : ℕ) :
    gbinom (x + 1) (k + 1) = gbinom x (k + 1) + gbinom x k := by
  have h1 := gbinom_absorb x k
  have h2 := gbinom_succ x k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  field_simp at h2
  linarith

lemma gbinom_nat (m k : ℕ) :
    gbinom (m : ℝ) k = if k ≤ m then (Nat.choose m k : ℝ) else 0 := by
  rw [gbinom_eq_prod]
  split_ifs with hkm
  · have hprod : (∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) = (Nat.descFactorial m k : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i ≤ m := by
        have := Finset.mem_range.mp hi
        omega
      rw [Nat.cast_sub him]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp
  · have hm : m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hzero : (∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) = 0 :=
      Finset.prod_eq_zero hm (sub_self _)
    rw [hzero, zero_div]

lemma sum_choose_div_eq (m : ℕ) :
    ∀ t : ℝ, 0 < t →
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (t + (k : ℝ)) * (Nat.choose m k : ℝ) =
        (Nat.factorial m : ℝ) / ∏ k ∈ Finset.range (m + 1), (t + (k : ℝ)) := by
  induction m with
  | zero =>
    intro t ht
    simp
  | succ m ih =>
    intro t ht
    have hsplit :
        ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k / (t + (k : ℝ)) * (Nat.choose (m + 1) k : ℝ) =
          (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (t + (k : ℝ)) * (Nat.choose m k : ℝ)) -
          (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((t + 1) + (k : ℝ)) * (Nat.choose m k : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.cast_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) / (t + ((k + 1 : ℕ) : ℝ)) * (Nat.choose (m + 1) (k + 1) : ℝ) =
            (-1 : ℝ) ^ (k + 1) / (t + ((k + 1 : ℕ) : ℝ)) * (Nat.choose m (k + 1) : ℝ) -
            (-1 : ℝ) ^ k / ((t + 1) + (k : ℝ)) * (Nat.choose m k : ℝ) := by
        intro k _
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hfirst :
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (k + 1) / (t + ((k + 1 : ℕ) : ℝ)) * (Nat.choose m (k + 1) : ℝ)) + 1 / t =
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (t + (k : ℝ)) * (Nat.choose m k : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
          mul_zero, add_zero]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.cast_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      linarith
    rw [hsplit, ih t ht, ih (t + 1) (by linarith)]
    have hprod1 : ∏ k ∈ Finset.range (m + 2), (t + (k : ℝ)) =
        (∏ k ∈ Finset.range (m + 1), (t + (k : ℝ))) * (t + ((m + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ _
    have hprod2 : ∏ k ∈ Finset.range (m + 2), (t + (k : ℝ)) =
        t * (∏ k ∈ Finset.range (m + 1), ((t + 1) + (k : ℝ))) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ => by ring
    have hp1 : ∏ k ∈ Finset.range (m + 1), (t + (k : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by positivity
    have hp2 : ∏ k ∈ Finset.range (m + 1), ((t + 1) + (k : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by positivity
    have htm : t + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have ht0 : t ≠ 0 := ht.ne'
    rw [Nat.factorial_succ]
    push_cast
    rw [hprod1]
    have hrel : (∏ k ∈ Finset.range (m + 1), (t + (k : ℝ))) * (t + ((m : ℝ) + 1)) =
        t * (∏ k ∈ Finset.range (m + 1), ((t + 1) + (k : ℝ))) := by
      have := hprod1.symm.trans hprod2
      push_cast at this
      exact this
    field_simp
    nlinarith

lemma tendsto_S_nat (m : ℕ) :
    Tendsto (S (m : ℝ)) atTop (nhds (Nat.factorial m : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      S (m : ℝ) n = (Nat.factorial m : ℝ) *
        ∏ k ∈ Finset.range (m + 1), ((n : ℝ) / ((n : ℝ) + (k : ℝ))) := by
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have hnm : m ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [S]
    have hsum2 :
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (m : ℝ) k =
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * (Nat.choose m k : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      rw [gbinom_nat, if_pos hkm]
    have hsum_full :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (m : ℝ) k =
          (Nat.factorial m : ℝ) / ∏ k ∈ Finset.range (m + 1), ((n : ℝ) + (k : ℝ)) := by
      have : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (m : ℝ) k =
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (m : ℝ) k := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkm => ?_
        have hkgt : ¬ k ≤ m := by
          simp only [Finset.mem_range] at hkm
          omega
        rw [gbinom_nat, if_neg hkgt, mul_zero]
      rw [this, hsum2, sum_choose_div_eq m (n : ℝ) hnpos]
    rw [hsum_full]
    have hrpow : (n : ℝ) ^ ((m : ℝ) + 1) = (n : ℝ) ^ (m + 1) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [hrpow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    ring
  rw [tendsto_congr' hev]
  have hprod : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (m + 1), ((n : ℝ) / ((n : ℝ) + (k : ℝ))))
      atTop (nhds 1) := by
    have : (1 : ℝ) = ∏ _k ∈ Finset.range (m + 1), (1 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetProd _ fun k _ => ?_
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (k : ℝ) / (n : ℝ))) atTop (nhds (1 / (1 + 0))) := by
      refine tendsto_const_nhds.div ?_ (by norm_num)
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (n : ℝ) ≠ 0 := by positivity
    field_simp
  simpa using tendsto_const_nhds.mul hprod

/-! ### Section 2: Binomial asymptotic via Euler's GammaSeq -/

lemma neg_one_pow_mul_gbinom (x : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * gbinom x k =
      (∏ j ∈ Finset.range k, (-x + (j : ℝ))) / (Nat.factorial k : ℝ) := by
  rw [gbinom_eq_prod, mul_div_assoc']
  have hpow : (-1 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℝ) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => by ring

lemma tendsto_rpow_mul_gbinom (x : ℝ) (hx : ∀ m : ℕ, x ≠ (m : ℝ)) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (x + 1) * ((-1 : ℝ) ^ k * gbinom x k))
      atTop (nhds (1 / Real.Gamma (-x))) := by
  have hneg : ∀ m : ℕ, -x ≠ -(m : ℝ) := fun m h => hx m (by linarith)
  have hGamma_ne : Real.Gamma (-x) ≠ 0 := Real.Gamma_ne_zero hneg
  have hseq := Real.GammaSeq_tendsto_Gamma (-x)
  have hratio : Tendsto (fun k : ℕ => (k : ℝ) / (-x + (k : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((-x) / (k : ℝ) + 1)) atTop (nhds (1 / (0 + 1))) := by
      refine tendsto_const_nhds.div ?_ (by norm_num)
      exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    simp only [zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈|x|⌉₊] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
      positivity
    have hkx : -x + (k : ℝ) ≠ 0 := by
      have h1' : |x| < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hk)
      have h2' : -|x| ≤ -x := neg_le_neg (le_abs_self x)
      linarith
    field_simp
  have hdiv : Tendsto (fun k : ℕ => ((k : ℝ) / (-x + (k : ℝ))) / Real.GammaSeq (-x) k)
      atTop (nhds (1 / Real.Gamma (-x))) := hratio.div hseq hGamma_ne
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hne : -x + (k : ℝ) ≠ 0 := fun h => hneg k (by linarith)
  have hprod_ne : (∏ j ∈ Finset.range k, (-x + (j : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h => hneg j (by linarith)
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hkrpow : (k : ℝ) ^ (x + 1) * (k : ℝ) ^ (-x) = (k : ℝ) := by
    rw [← Real.rpow_add hkpos]
    have : x + 1 + -x = 1 := by ring
    rw [this, Real.rpow_one]
  rw [neg_one_pow_mul_gbinom, Real.GammaSeq, Finset.prod_range_succ]
  have hkrpow_ne : (k : ℝ) ^ (-x) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
  field_simp
  nlinarith

/-! ### Section 3: Riemann sum, Cesaro mean, and base case x ≤ -2 -/

lemma tendsto_cesaro_zero {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd : Tendsto d atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, d k) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hd (ε / 2) (by linarith)
  set C : ℝ := ∑ k ∈ Finset.Icc 1 K, d k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => hd0 k
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (max K N0) 1, fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN0 : N0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, mul_add]
    have htail : ∑ k ∈ Finset.Icc (K + 1) n, d k ≤ (n : ℝ) * (ε / 2) := by
      have hle : ∑ k ∈ Finset.Icc (K + 1) n, d k ≤ ∑ _k ∈ Finset.Icc (K + 1) n, (ε / 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : K ≤ k := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        have hdk := hK k hkK
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 k)] at hdk
        exact hdk.le
      refine hle.trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((n + 1 - (K + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show n + 1 - (K + 1) ≤ n by omega)
      nlinarith
    have hhead : (1 / (n : ℝ)) * C < ε / 2 := by
      have h1 : 2 * C / ε < (n : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hnN0)
      have h2 : 2 * C < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [one_div, inv_mul_lt_iff₀ hnpos]
      linarith
    have htail2 : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (K + 1) n, d k ≤ ε / 2 := by
      rw [one_div, inv_mul_le_iff₀ hnpos]
      linarith
    linarith
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hd0 k)

lemma tendsto_riemann_sum_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  have huc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_lt : 1 / (n : ℝ) < δ := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hnN0)
    rw [div_lt_iff₀ hnpos]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  let pts : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  have hint_sub : ∀ k ∈ Finset.range n,
      IntervalIntegrable f MeasureTheory.volume (pts k) (pts (k + 1)) := by
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le]
    · intro t ht
      refine ⟨le_trans (by positivity) ht.1, le_trans ht.2 ?_⟩
      dsimp [pts]
      rw [div_le_one hnpos]
      exact_mod_cast hkn
    · dsimp [pts]
      gcongr
      omega
  have hint_split : ∑ k ∈ Finset.range n, ∫ t in pts k..pts (k + 1), f t =
      ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := n)
      (fun k hk => hint_sub k (Finset.mem_range.mpr hk))
    have hp0 : pts 0 = 0 := by simp [pts]
    have hpn : pts n = 1 := by simp [pts, div_self hnpos.ne']
    rw [hp0, hpn] at h
    exact h
  have hsum_eq : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) =
      ∑ k ∈ Finset.range n, ∫ _t in pts k..pts (k + 1), f (pts (k + 1)) := by
    have hreidx : ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) =
        ∑ k ∈ Finset.range n, f (pts (k + 1)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have : k - 1 + 1 = k := by omega
        simp [pts, this]
    rw [hreidx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [pts]
    push_cast
    have : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
    rw [this]
  rw [Real.dist_eq, hsum_eq, ← hint_split, ← Finset.sum_sub_distrib]
  have hnorm_sum : ‖∑ k ∈ Finset.range n,
      ((∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t)‖ ≤
      ∑ k ∈ Finset.range n,
        ‖(∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t‖ :=
    norm_sum_le _ _
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖(∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t‖ ≤
        (ε / 2) * (1 / (n : ℝ)) := by
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk)]
    have hle_pt : pts k ≤ pts (k + 1) := by
      dsimp [pts]
      gcongr
      omega
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := pts k) (b := pts (k + 1)) (f := fun t => f (pts (k + 1)) - f t) ?_
    · refine hbound.trans_eq ?_
      dsimp [pts]
      push_cast
      have hsub : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
      rw [hsub, abs_of_nonneg (by positivity)]
    · intro t ht
      rw [Set.uIoc_of_le hle_pt] at ht
      have hmem1 : pts (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by dsimp [pts]; positivity, ?_⟩
        dsimp [pts]
        rw [div_le_one hnpos]
        exact_mod_cast hkn
      have hmem2 : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by dsimp [pts]; positivity) ht.1.le, le_trans ht.2 hmem1.2⟩
      have hdist : dist (pts (k + 1)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        have : pts (k + 1) - t ≤ pts (k + 1) - pts k := sub_le_sub_left ht.1.le _
        have hsub : pts (k + 1) - pts k = 1 / (n : ℝ) := by
          dsimp [pts]; push_cast; ring
        linarith
      have hfd := hδf (pts (k + 1)) hmem1 t hmem2 hdist
      rw [Real.dist_eq] at hfd
      exact hfd.le
  have htot : |∑ k ∈ Finset.range n,
      ((∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t)| ≤
      ε / 2 := by
    calc |∑ k ∈ Finset.range n,
          ((∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t)|
        = ‖∑ k ∈ Finset.range n,
          ((∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t)‖ := rfl
      _ ≤ ∑ k ∈ Finset.range n,
          ‖(∫ _t in pts k..pts (k + 1), f (pts (k + 1))) - ∫ t in pts k..pts (k + 1), f t‖ := hnorm_sum
      _ ≤ ∑ _k ∈ Finset.range n, ((ε / 2) * (1 / (n : ℝ))) := Finset.sum_le_sum hterm_le
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  linarith

lemma tendsto_S_neg_le_neg_two {a : ℝ} (ha : 2 ≤ a) :
    Tendsto (S (-a)) atTop
      (nhds ((1 / Real.Gamma a) * ∫ t in (0 : ℝ)..1, t ^ (a - 1) / (1 + t))) := by
  have hx : ∀ m : ℕ, -a ≠ (m : ℝ) := fun m h => by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  let f : ℝ → ℝ := fun t => t ^ (a - 1) / (1 + t)
  let c : ℕ → ℝ := fun k => (k : ℝ) ^ (-a + 1) * ((-1 : ℝ) ^ k * gbinom (-a) k)
  let L : ℝ := 1 / Real.Gamma a
  have hc : Tendsto c atTop (nhds L) := by
    simpa [c, L] using tendsto_rpow_mul_gbinom (-a) hx
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Real.continuous_rpow_const (by linarith : 0 ≤ a - 1)).continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
    · intro t ht
      linarith [ht.1]
  have hf_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1 := by
    intro t ht
    refine ⟨div_nonneg (Real.rpow_nonneg ht.1 _) (by linarith [ht.1]), ?_⟩
    rw [div_le_one (by linarith [ht.1])]
    have h1 : t ^ (a - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
    linarith [ht.1]
  have hriem : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) :=
    tendsto_riemann_sum_unit hf_cont
  have hces : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, |c k - L|)
      atTop (nhds 0) := by
    refine tendsto_cesaro_zero (fun k => abs_nonneg _) ?_
    simpa using (hc.sub (tendsto_const_nhds (x := L))).abs
  have herr : Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * (c k - L)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hces
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * (c k - L)|
        ≤ ∑ k ∈ Finset.Icc 1 n, |f ((k : ℝ) / (n : ℝ)) * (c k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, |c k - L| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hmem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one hnpos]
            exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hfb := hf_bound _ hmem
          rw [abs_mul, abs_of_nonneg hfb.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hfb.2
  have h0term : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < a)).comp tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-a) +
      L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))) +
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * (c k - L))
      atTop (nhds (0 + L * (∫ t in (0 : ℝ)..1, f t) + 0)) :=
    (h0term.add (tendsto_const_nhds.mul hriem)).add herr
  simp only [zero_add, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [S]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hsplit, Finset.sum_insert hnotmem, mul_add]
  have hzero_term :
      (n : ℝ) ^ (-a + 1) * ((-1 : ℝ) ^ 0 / ((n : ℝ) + (0 : ℕ)) * gbinom (-a) 0) = (n : ℝ) ^ (-a) := by
    simp only [pow_zero, Nat.cast_zero, add_zero, gbinom_zero, mul_one]
    rw [mul_one_div, ← Real.rpow_sub_one hnpos.ne']
    ring_nf
  have htail_eq :
      (n : ℝ) ^ (-a + 1) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (-a) k =
      L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))) +
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * (c k - L) := by
    have hrhs :
        L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))) +
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * (c k - L) =
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) * c k := by
      rw [← mul_assoc, mul_comm L (1 / (n : ℝ)), mul_assoc, ← mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    dsimp only [f, c]
    rw [Real.div_rpow hkpos.le hnpos.le]
    have hkpow : (k : ℝ) ^ (a - 1) * (k : ℝ) ^ (-a + 1) = 1 := by
      rw [← Real.rpow_add hkpos]
      have : a - 1 + (-a + 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hnpow : (n : ℝ) ^ (-a + 1) * (n : ℝ) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hnpos]
      have : -a + 1 + (a - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have h1kn : 1 + (k : ℝ) / (n : ℝ) ≠ 0 := by positivity
    have hnpow_ne : (n : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
    field_simp
    calc (n : ℝ) ^ (-a + 1) * gbinom (-a) k * (n : ℝ) ^ (a - 1)
        = ((n : ℝ) ^ (-a + 1) * (n : ℝ) ^ (a - 1)) * gbinom (-a) k := by ring
      _ = gbinom (-a) k := by rw [hnpow, one_mul]
      _ = gbinom (-a) k * ((k : ℝ) ^ (a - 1) * (k : ℝ) ^ (-a + 1)) := by rw [hkpow, mul_one]
      _ = gbinom (-a) k * (k : ℝ) ^ (a - 1) * (k : ℝ) ^ (-a + 1) := by ring
  rw [hzero_term, htail_eq, add_assoc]

/-! ### Section 4: Digamma functional equation, monotonicity, and integral identity -/

lemma psi_add_one {u : ℝ} (hu : ∀ m : ℕ, u ≠ -(m : ℝ)) :
    psi (u + 1) = psi u + 1 / u := by
  have hu0 : u ≠ 0 := by simpa using hu 0
  have hu1 : ∀ m : ℕ, u + 1 ≠ -(m : ℝ) := fun m h => hu (m + 1) (by push_cast; linarith)
  have hdiff_u : DifferentiableAt ℝ Real.Gamma u := Real.differentiableAt_Gamma hu
  have hdiff_u1 : DifferentiableAt ℝ Real.Gamma (u + 1) := Real.differentiableAt_Gamma hu1
  have hev : (fun x : ℝ => Real.Gamma (x + 1)) =ᶠ[nhds u] (fun x : ℝ => x * Real.Gamma x) := by
    have hmem : {x : ℝ | x ≠ 0} ∈ nhds u := isOpen_ne.mem_nhds hu0
    filter_upwards [hmem] with x hx
    exact Real.Gamma_add_one hx
  have hderiv1 : HasDerivAt (fun x : ℝ => x * Real.Gamma x)
      (1 * Real.Gamma u + u * deriv Real.Gamma u) u :=
    (hasDerivAt_id u).mul hdiff_u.hasDerivAt
  have hderiv2 : HasDerivAt (fun x : ℝ => Real.Gamma (x + 1)) (deriv Real.Gamma (u + 1)) u := by
    have := hdiff_u1.hasDerivAt.comp u ((hasDerivAt_id u).add_const 1)
    simpa [Function.comp_def] using this
  have hderiv_eq : deriv Real.Gamma (u + 1) = Real.Gamma u + u * deriv Real.Gamma u := by
    have := (hderiv1.congr_of_eventuallyEq hev).unique hderiv2
    linarith
  have hGu : Real.Gamma u ≠ 0 := Real.Gamma_ne_zero hu
  rw [psi, psi, hderiv_eq, Real.Gamma_add_one hu0]
  field_simp
  ring

lemma psi_monotoneOn_Ioi : MonotoneOn psi (Set.Ioi 0) := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (Real.log ∘ Real.Gamma) (psi x) x := by
    intro x hx
    have hx' : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [Set.mem_Ioi.mp hx]
    have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (Set.mem_Ioi.mp hx)
    have hd := (Real.differentiableAt_Gamma hx').hasDerivAt.log hGpos.ne'
    simpa [psi, Function.comp_def] using hd
  have hmono : MonotoneOn (deriv (Real.log ∘ Real.Gamma)) (Set.Ioi 0) :=
    hconv.monotoneOn_deriv (fun x hx => (hderiv x hx).differentiableAt)
  intro x hx y hy hxy
  have h1 := (hderiv x hx).deriv
  have h2 := (hderiv y hy).deriv
  rw [← h1, ← h2]
  exact hmono hx hy hxy

lemma psi_add_nat {u : ℝ} (hu : 0 < u) (N : ℕ) :
    psi (u + (N : ℝ)) - psi u = ∑ m ∈ Finset.range N, 1 / (u + (m : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpos : ∀ m : ℕ, u + (N : ℝ) ≠ -(m : ℝ) := fun m h => by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hstep := psi_add_one hpos
    push_cast
    have heq : u + ((N : ℝ) + 1) = (u + (N : ℝ)) + 1 := by ring
    rw [heq, hstep]
    ring

lemma tendsto_partial_sum_digamma {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)))
      atTop (nhds ((psi ((a + 1) / 2) - psi (a / 2)) / 2)) := by
  let u : ℝ := a / 2
  have hu : 0 < u := by positivity
  have hu12 : 0 < u + 1 / 2 := by linarith
  have hrem : Tendsto (fun N : ℕ => (psi (u + 1 / 2 + (N : ℝ)) - psi (u + (N : ℝ))) / 2)
      atTop (nhds 0) := by
    have hbound : Tendsto (fun N : ℕ => (1 / (u + (N : ℝ))) / 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (u + (N : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop u tendsto_natCast_atTop_atTop)
      simpa using h1.div_const 2
    refine squeeze_zero ?_ ?_ hbound
    · intro N
      have h1 : u + (N : ℝ) ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; positivity
      have h2 : u + 1 / 2 + (N : ℝ) ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; positivity
      have hle := psi_monotoneOn_Ioi h1 h2 (by linarith)
      linarith
    · intro N
      have h2 : u + 1 / 2 + (N : ℝ) ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; positivity
      have h3 : u + (N : ℝ) + 1 ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; positivity
      have hle := psi_monotoneOn_Ioi h2 h3 (by linarith)
      have hne : ∀ m : ℕ, u + (N : ℝ) ≠ -(m : ℝ) := fun m h => by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hstep := psi_add_one hne
      linarith
  have hlim : Tendsto (fun N : ℕ =>
      (psi ((a + 1) / 2) - psi (a / 2)) / 2 -
      (psi (u + 1 / 2 + (N : ℝ)) - psi (u + (N : ℝ))) / 2)
      atTop (nhds ((psi ((a + 1) / 2) - psi (a / 2)) / 2 - 0)) :=
    tendsto_const_nhds.sub hrem
  rw [sub_zero] at hlim
  refine hlim.congr fun N => ?_
  have h1 := psi_add_nat hu N
  have h2 := psi_add_nat hu12 N
  have hu_eq : u + 1 / 2 = (a + 1) / 2 := by dsimp [u]; ring
  have hsub :
      (psi ((a + 1) / 2) - psi (a / 2)) / 2 -
      (psi (u + 1 / 2 + (N : ℝ)) - psi (u + (N : ℝ))) / 2 =
      ((psi (u + (N : ℝ)) - psi u) - (psi (u + 1 / 2 + (N : ℝ)) - psi (u + 1 / 2))) / 2 := by
    rw [hu_eq]; dsimp [u]; ring
  rw [hsub, h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [u]
  have hne1 : a / 2 + (m : ℝ) ≠ 0 := by positivity
  have hne2 : a / 2 + 1 / 2 + (m : ℝ) ≠ 0 := by positivity
  have hne3 : a + 2 * (m : ℝ) ≠ 0 := by positivity
  have hne4 : a + 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma integral_rpow_div_one_add_eq {a : ℝ} (ha : 2 ≤ a) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) / (1 + t) = (psi ((a + 1) / 2) - psi (a / 2)) / 2 := by
  have ha_pos : 0 < a := by linarith
  have h1 := tendsto_partial_sum_digamma ha_pos
  have h2 : Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)))
      atTop (nhds (∫ t in (0 : ℝ)..1, t ^ (a - 1) / (1 + t))) := by
    have hrem : Tendsto (fun N : ℕ =>
        ∫ t in (0 : ℝ)..1, t ^ (a + 2 * (N : ℝ) - 1) / (1 + t)) atTop (nhds 0) := by
      have htop : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        exact this.atTop_add tendsto_const_nhds
      refine squeeze_zero ?_ ?_ htop
      · intro N
        refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
        exact div_nonneg (Real.rpow_nonneg ht.1 _) (by linarith [ht.1])
      · intro N
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (a + 2 * (N : ℝ) - 1) / (1 + t))
            MeasureTheory.volume 0 1 := by
          refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable
          · exact (Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (N : ℝ) - 1)).continuousOn
          · exact (continuous_const.add continuous_id).continuousOn
          · intro t ht
            rw [Set.uIcc_of_le (by norm_num)] at ht
            linarith [ht.1]
        have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (2 * (N : ℝ)))
            MeasureTheory.volume 0 1 :=
          (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * (N : ℝ))).intervalIntegrable 0 1
        have hle : ∫ t in (0 : ℝ)..1, t ^ (a + 2 * (N : ℝ) - 1) / (1 + t) ≤
            ∫ t in (0 : ℝ)..1, t ^ (2 * (N : ℝ)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t ht => ?_
          rw [div_le_iff₀ (by linarith [ht.1])]
          have hr1 : t ^ (a + 2 * (N : ℝ) - 1) ≤ t ^ (2 * (N : ℝ)) := by
            rcases eq_or_lt_of_le ht.1 with rfl | htpos
            · rw [Real.zero_rpow (by linarith : a + 2 * (N : ℝ) - 1 ≠ 0)]
              exact Real.rpow_nonneg le_rfl _
            · exact Real.rpow_le_rpow_of_exponent_ge htpos ht.2 (by linarith)
          have hr2 : 0 ≤ t ^ (2 * (N : ℝ)) := Real.rpow_nonneg ht.1 _
          nlinarith [ht.1]
        refine hle.trans_eq ?_
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * (N : ℝ)))]
        rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have hlim : Tendsto (fun N : ℕ =>
        (∫ t in (0 : ℝ)..1, t ^ (a - 1) / (1 + t)) -
        ∫ t in (0 : ℝ)..1, t ^ (a + 2 * (N : ℝ) - 1) / (1 + t))
        atTop (nhds ((∫ t in (0 : ℝ)..1, t ^ (a - 1) / (1 + t)) - 0)) :=
      tendsto_const_nhds.sub hrem
    rw [sub_zero] at hlim
    refine hlim.congr fun N => ?_
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hint_main : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) / (1 + t))
        MeasureTheory.volume 0 1 := by
      refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable
      · exact (Real.continuous_rpow_const (by linarith : 0 ≤ a - 1)).continuousOn
      · exact (continuous_const.add continuous_id).continuousOn
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        linarith [ht.1]
    have hint_rem : IntervalIntegrable (fun t : ℝ => t ^ (a + 2 * (N : ℝ) - 1) / (1 + t))
        MeasureTheory.volume 0 1 := by
      refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable
      · exact (Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (N : ℝ) - 1)).continuousOn
      · exact (continuous_const.add continuous_id).continuousOn
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        linarith [ht.1]
    have hint_term : ∀ m ∈ Finset.range N,
        IntervalIntegrable (fun t : ℝ => t ^ (a + 2 * (m : ℝ) - 1) - t ^ (a + 2 * (m : ℝ)))
          MeasureTheory.volume 0 1 := fun m _ => by
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ((Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (m : ℝ) - 1)).sub
        (Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (m : ℝ)))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint_main hint_rem]
    have hfun_eq : Set.EqOn
        (fun t : ℝ => t ^ (a - 1) / (1 + t) - t ^ (a + 2 * (N : ℝ) - 1) / (1 + t))
        (fun t : ℝ => ∑ m ∈ Finset.range N, (t ^ (a + 2 * (m : ℝ) - 1) - t ^ (a + 2 * (m : ℝ))))
        (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp only [Real.zero_rpow (by linarith : a - 1 ≠ 0),
          Real.zero_rpow (by linarith : a + 2 * (N : ℝ) - 1 ≠ 0), zero_div, sub_self]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [Real.zero_rpow (by linarith : a + 2 * (m : ℝ) - 1 ≠ 0),
          Real.zero_rpow (by linarith : a + 2 * (m : ℝ) ≠ 0), sub_self]
      · have h1t : 1 + t ≠ 0 := by linarith
        have hgeom : (1 - t ^ 2) * ∑ m ∈ Finset.range N, (t ^ 2) ^ m = 1 - (t ^ 2) ^ N := by
          have := geom_sum_mul (t ^ 2) N
          linarith
        have hpow_nat : ∀ k : ℕ, (t ^ 2) ^ k = t ^ (2 * (k : ℝ)) := fun k => by
          rw [← pow_mul, ← Real.rpow_natCast]
          push_cast
          rfl
        have hsum_id :
            ∑ m ∈ Finset.range N, (t ^ (a + 2 * (m : ℝ) - 1) - t ^ (a + 2 * (m : ℝ))) =
              t ^ (a - 1) * (1 - t) * ∑ m ∈ Finset.range N, (t ^ 2) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hpow_nat m]
          have h1' : t ^ (a + 2 * (m : ℝ) - 1) = t ^ (a - 1) * t ^ (2 * (m : ℝ)) := by
            rw [← Real.rpow_add htpos]; ring_nf
          have h2' : t ^ (a + 2 * (m : ℝ)) = t ^ (a - 1) * t * t ^ (2 * (m : ℝ)) := by
            calc t ^ (a + 2 * (m : ℝ))
                = t ^ ((a - 1) + 1 + 2 * (m : ℝ)) := by congr 1; ring
              _ = t ^ ((a - 1) + 1) * t ^ (2 * (m : ℝ)) := Real.rpow_add htpos _ _
              _ = t ^ (a - 1) * t ^ (1 : ℝ) * t ^ (2 * (m : ℝ)) := by rw [Real.rpow_add htpos]
              _ = t ^ (a - 1) * t * t ^ (2 * (m : ℝ)) := by rw [Real.rpow_one]
          rw [h1', h2']
          ring
        have hNpow : t ^ (a + 2 * (N : ℝ) - 1) = t ^ (a - 1) * (t ^ 2) ^ N := by
          rw [hpow_nat N, ← Real.rpow_add htpos]; ring_nf
        dsimp only
        rw [hsum_id, hNpow]
        field_simp
        calc 1 - (t ^ 2) ^ N
            = (1 - t ^ 2) * ∑ m ∈ Finset.range N, (t ^ 2) ^ m := hgeom.symm
          _ = (1 + t) * (1 - t) * ∑ m ∈ Finset.range N, (t ^ 2) ^ m := by ring
    rw [intervalIntegral.integral_congr hfun_eq, intervalIntegral.integral_finsetSum hint_term]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (a + 2 * (m : ℝ) - 1)) MeasureTheory.volume 0 1 :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (m : ℝ) - 1)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (a + 2 * (m : ℝ))) MeasureTheory.volume 0 1 :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ a + 2 * (m : ℝ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi1 hi2,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a + 2 * (m : ℝ) - 1)),
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a + 2 * (m : ℝ)))]
    have he1 : a + 2 * (m : ℝ) - 1 + 1 = a + 2 * (m : ℝ) := by ring
    rw [he1, Real.one_rpow, Real.one_rpow,
      Real.zero_rpow (by linarith : a + 2 * (m : ℝ) ≠ 0),
      Real.zero_rpow (by linarith : a + 2 * (m : ℝ) + 1 ≠ 0),
      sub_zero]
  exact tendsto_nhds_unique h2 h1

lemma tendsto_S_le_neg_two {x : ℝ} (hx : x ≤ -2) :
    Tendsto (S x) atTop (nhds (hadamardH (x + 1))) := by
  have ha : 2 ≤ -x := by linarith
  have h1 := tendsto_S_neg_le_neg_two ha
  rw [neg_neg, integral_rpow_div_one_add_eq ha] at h1
  convert h1 using 2
  rw [hadamardH]
  have e1 : 1 - (x + 1) / 2 = (-x + 1) / 2 := by ring
  have e2 : (1 - (x + 1)) / 2 = -x / 2 := by ring
  have e3 : 1 - (x + 1) = -x := by ring
  rw [e1, e2, e3]
  ring

/-! ### Section 5: Exact shift x ↦ x + 1 and full theorem -/

lemma hadamardH_shift {x : ℝ} (hx : ∀ m : ℕ, x ≠ (m : ℝ)) (hx1 : ∀ m : ℕ, x + 1 ≠ (m : ℝ)) :
    hadamardH (x + 2) = (x + 1) * hadamardH (x + 1) + 1 / Real.Gamma (-x) := by
  have hx1_ne : x + 1 ≠ 0 := by simpa using hx1 0
  have hnegx : ∀ m : ℕ, -x ≠ -(m : ℝ) := fun m h => hx m (by linarith)
  have hnegx1 : ∀ m : ℕ, -x - 1 ≠ -(m : ℝ) := fun m h => hx1 m (by linarith)
  have hGx : Real.Gamma (-x) ≠ 0 := Real.Gamma_ne_zero hnegx
  have hGx1 : Real.Gamma (-x - 1) ≠ 0 := Real.Gamma_ne_zero hnegx1
  have hGrel : Real.Gamma (-x) = -(x + 1) * Real.Gamma (-x - 1) := by
    have h := Real.Gamma_add_one (s := -x - 1) (fun h => hx1_ne (by linarith))
    have he : -x - 1 + 1 = -x := by ring
    rw [he] at h
    linarith
  have hu : ∀ m : ℕ, (-x - 1) / 2 ≠ -(m : ℝ) := fun m h => by
    have := hx1 (2 * m)
    push_cast at this
    exact this (by linarith)
  have hpsi := psi_add_one hu
  rw [hadamardH, hadamardH]
  have e1 : 1 - (x + 2) / 2 = -x / 2 := by ring
  have e2 : (1 - (x + 2)) / 2 = (-x - 1) / 2 := by ring
  have e3 : 1 - (x + 2) = -x - 1 := by ring
  have e4 : 1 - (x + 1) / 2 = (-x - 1) / 2 + 1 := by ring
  have e5 : (1 - (x + 1)) / 2 = -x / 2 := by ring
  have e6 : 1 - (x + 1) = -x := by ring
  rw [e1, e2, e3, e4, e5, e6, hpsi, hGrel]
  have h1u : (1 : ℝ) / ((-x - 1) / 2) = -2 / (x + 1) := by
    have hnegx1_ne : -x - 1 ≠ 0 := fun h => hx1_ne (by linarith)
    field_simp
    ring
  rw [h1u]
  field_simp
  ring

lemma sum_alt_gbinom_succ (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * gbinom (x + 1) (k + 1) =
      1 - (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * gbinom (x + 1) (k + 1) =
        (-1 : ℝ) ^ k * gbinom x k - (-1 : ℝ) ^ (k + 1) * gbinom x (k + 1) := by
    intro k _
    rw [gbinom_pascal, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  have htele := Finset.sum_range_sub' (fun k => (-1 : ℝ) ^ k * gbinom x k) (n + 1)
  simp only [pow_zero, gbinom_zero, one_mul] at htele
  exact htele

lemma S_shift_identity (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (x + 1) * S x n =
      -((n : ℝ) ^ (x + 1) * (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1)) +
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1) * S (x + 1) (n - 1) +
      (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) *
        ((-1 : ℝ) ^ n / (2 * (n : ℝ) - 1) * gbinom (x + 1) n +
         (-1 : ℝ) ^ (n + 1) / (2 * (n : ℝ)) * gbinom (x + 1) (n + 1)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let a : ℕ → ℝ := fun j => (-1 : ℝ) ^ j / (((n : ℝ) - 1) + (j : ℝ)) * gbinom (x + 1) j
  have hstep1 :
      (x + 1) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom x k =
        (1 - (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1)) +
        ((n : ℝ) - 1) * ∑ k ∈ Finset.range (n + 1), a (k + 1) := by
    rw [Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (x + 1) * ((-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom x k) =
          (-1 : ℝ) ^ k * gbinom (x + 1) (k + 1) + ((n : ℝ) - 1) * a (k + 1) := by
      intro k _
      have habs := gbinom_absorb x k
      dsimp only [a]
      rw [pow_succ]
      push_cast
      have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have hnk' : (n : ℝ) - 1 + ((k : ℝ) + 1) = (n : ℝ) + (k : ℝ) := by ring
      rw [hnk']
      field_simp
      nlinarith
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_alt_gbinom_succ]
  have hsum_a :
      ∑ k ∈ Finset.range (n + 1), a (k + 1) =
        (∑ j ∈ Finset.range n, a j) - a 0 + a n + a (n + 1) := by
    have h1 : ∑ j ∈ Finset.range (n + 2), a j = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have h2 : ∑ j ∈ Finset.range (n + 2), a j = (∑ j ∈ Finset.range n, a j) + a n + a (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith
  have ha0 : ((n : ℝ) - 1) * a 0 = 1 := by
    dsimp only [a]
    simp only [pow_zero, Nat.cast_zero, add_zero, gbinom_zero, mul_one]
    exact mul_one_div_cancel hn1pos.ne'
  have hS_prev :
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1) * S (x + 1) (n - 1) =
        (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) * ∑ j ∈ Finset.range n, a j := by
    rw [S]
    have hidx : n - 1 + 1 = n := by omega
    rw [hidx, hcast]
    have hpow :
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1) * ((n : ℝ) - 1) ^ (x + 1 + 1) =
          (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) := by
      rw [Real.div_rpow hnpos.le hn1pos.le, Real.rpow_add hn1pos (x + 1) 1, Real.rpow_one]
      have hne : ((n : ℝ) - 1) ^ (x + 1) ≠ 0 := (Real.rpow_pos_of_pos hn1pos _).ne'
      field_simp
    rw [← mul_assoc, hpow]
  have han : a n = (-1 : ℝ) ^ n / (2 * (n : ℝ) - 1) * gbinom (x + 1) n := by
    dsimp only [a]; ring_nf
  have han1 : a (n + 1) = (-1 : ℝ) ^ (n + 1) / (2 * (n : ℝ)) * gbinom (x + 1) (n + 1) := by
    dsimp only [a]; push_cast; ring_nf
  rw [S, ← mul_assoc, mul_comm (x + 1), mul_assoc, hstep1, hsum_a, hS_prev, ← han, ← han1]
  have hlin :
      (1 - (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1)) +
      ((n : ℝ) - 1) * ((∑ j ∈ Finset.range n, a j) - a 0 + a n + a (n + 1)) =
      -((-1 : ℝ) ^ (n + 1) * gbinom x (n + 1)) +
      ((n : ℝ) - 1) * (∑ j ∈ Finset.range n, a j) +
      ((n : ℝ) - 1) * (a n + a (n + 1)) := by
    linarith [ha0]
  rw [hlin]
  ring

lemma tendsto_S_step {x : ℝ} (hx : ∀ m : ℕ, x ≠ (m : ℝ)) (hx1 : ∀ m : ℕ, x + 1 ≠ (m : ℝ))
    (hSx : Tendsto (S x) atTop (nhds (hadamardH (x + 1)))) :
    Tendsto (S (x + 1)) atTop (nhds (hadamardH (x + 2))) := by
  have hbn_x := tendsto_rpow_mul_gbinom x hx
  have hbn_x1 := tendsto_rpow_mul_gbinom (x + 1) hx1
  have hratio_sub : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1)) atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 - 1 / (n : ℝ))) atTop (nhds (1 / (1 - 0))) := by
        refine tendsto_const_nhds.div ?_ (by norm_num)
        exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simp only [sub_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnpos : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp
    simpa [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const 1 (x + 1) (Or.inl one_ne_zero)).tendsto.comp hbase
  have hratio_add : ∀ p : ℝ, Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ p) atTop (nhds 1) := by
    intro p
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + 1 / (n : ℝ))) atTop (nhds (1 / (1 + 0))) := by
        refine tendsto_const_nhds.div ?_ (by norm_num)
        exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simp only [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (n : ℝ) ≠ 0 := by positivity
      field_simp
    simpa [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase
  have hterm1 : Tendsto
      (fun n : ℕ => (n : ℝ) ^ (x + 1) * (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1))
      atTop (nhds (1 / Real.Gamma (-x))) := by
    have hshift : Tendsto
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (x + 1) * ((-1 : ℝ) ^ (n + 1) * gbinom x (n + 1)))
        atTop (nhds (1 / Real.Gamma (-x))) :=
      hbn_x.comp (tendsto_add_atTop_nat 1)
    have hmul := (hratio_add (x + 1)).mul hshift
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.div_rpow hnpos.le hn1pos.le]
    have hne : ((n : ℝ) + 1) ^ (x + 1) ≠ 0 := (Real.rpow_pos_of_pos hn1pos _).ne'
    field_simp
  have hterm2a : Tendsto
      (fun n : ℕ => (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) *
        ((-1 : ℝ) ^ n / (2 * (n : ℝ) - 1) * gbinom (x + 1) n))
      atTop (nhds 0) := by
    have hfac : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / (2 * (n : ℝ) - 1))
          atTop (nhds 0) := by
        have hnum : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 1) atTop atTop := by
          simpa [sub_eq_add_neg] using
            ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
              (tendsto_const_nhds (x := (-1 : ℝ)))
        exact hnum.div_atTop hden
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnpos : (n : ℝ) ≠ 0 := by positivity
      have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp
    have hmul := hfac.mul hbn_x1
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : (n : ℝ) ^ (x + 1 + 1) = (n : ℝ) ^ (x + 1) * (n : ℝ) := by
      rw [Real.rpow_add hnpos (x + 1) 1, Real.rpow_one]
    rw [hpow]
    have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  have hterm2b : Tendsto
      (fun n : ℕ => (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) *
        ((-1 : ℝ) ^ (n + 1) / (2 * (n : ℝ)) * gbinom (x + 1) (n + 1)))
      atTop (nhds 0) := by
    have hshift : Tendsto
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (x + 1 + 1) *
          ((-1 : ℝ) ^ (n + 1) * gbinom (x + 1) (n + 1)))
        atTop (nhds (1 / Real.Gamma (-(x + 1)))) :=
      hbn_x1.comp (tendsto_add_atTop_nat 1)
    have hfac : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 0) := by
        have hnum : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        exact hnum.div_atTop hden
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hmul := ((hratio_add (x + 1 + 1)).mul hfac).mul hshift
    rw [mul_zero, zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.div_rpow hnpos.le hn1pos.le,
      Real.rpow_add hnpos (x + 1) 1, Real.rpow_one]
    have hne : ((n : ℝ) + 1) ^ (x + 1 + 1) ≠ 0 := (Real.rpow_pos_of_pos hn1pos _).ne'
    field_simp
  have hprod_lim : Tendsto
      (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1) * S (x + 1) (n - 1))
      atTop (nhds (hadamardH (x + 2))) := by
    have hrhs : Tendsto
        (fun n : ℕ =>
          (x + 1) * S x n +
          (n : ℝ) ^ (x + 1) * (-1 : ℝ) ^ (n + 1) * gbinom x (n + 1) -
          ((n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) *
            ((-1 : ℝ) ^ n / (2 * (n : ℝ) - 1) * gbinom (x + 1) n) +
           (n : ℝ) ^ (x + 1) * ((n : ℝ) - 1) *
            ((-1 : ℝ) ^ (n + 1) / (2 * (n : ℝ)) * gbinom (x + 1) (n + 1))))
        atTop (nhds ((x + 1) * hadamardH (x + 1) + 1 / Real.Gamma (-x) - (0 + 0))) :=
      ((tendsto_const_nhds.mul hSx).add hterm1).sub (hterm2a.add hterm2b)
    rw [add_zero, sub_zero, ← hadamardH_shift hx hx1] at hrhs
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hid := S_shift_identity x hn
    linarith
  have hprev : Tendsto (fun n : ℕ => S (x + 1) (n - 1)) atTop (nhds (hadamardH (x + 2))) := by
    have hdiv := hprod_lim.div hratio_sub one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hne : ((n : ℝ) / ((n : ℝ) - 1)) ^ (x + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos hnpos hn1pos) _).ne'
    dsimp only [Pi.div_apply]
    field_simp
  have hcomp := hprev.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using hcomp

lemma tendsto_S_non_nat (x : ℝ) (hx : ∀ m : ℕ, x ≠ (m : ℝ)) :
    Tendsto (S x) atTop (nhds (hadamardH (x + 1))) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (x + 2)
  have hbase : x - (M : ℝ) ≤ -2 := by linarith
  have hind : ∀ k : ℕ, k ≤ M →
      Tendsto (S (x - (M : ℝ) + (k : ℝ))) atTop (nhds (hadamardH (x - (M : ℝ) + (k : ℝ) + 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using tendsto_S_le_neg_two hbase
    | succ k ih =>
      intro hk
      have hkM : k ≤ M := by omega
      have hcur := ih hkM
      have hne0 : ∀ m : ℕ, x - (M : ℝ) + (k : ℝ) ≠ (m : ℝ) := fun m h => by
        have := hx (m + (M - k))
        have hcast : ((m + (M - k) : ℕ) : ℝ) = (m : ℝ) + ((M : ℝ) - (k : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_sub hkM]
        exact this (by linarith)
      have hne1 : ∀ m : ℕ, (x - (M : ℝ) + (k : ℝ)) + 1 ≠ (m : ℝ) := fun m h => by
        have := hx (m + (M - (k + 1)))
        have hcast : ((m + (M - (k + 1)) : ℕ) : ℝ) = (m : ℝ) + ((M : ℝ) - ((k : ℝ) + 1)) := by
          rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
        exact this (by linarith)
      have hstep := tendsto_S_step hne0 hne1 hcur
      have heq1 : x - (M : ℝ) + ((k + 1 : ℕ) : ℝ) = (x - (M : ℝ) + (k : ℝ)) + 1 := by
        push_cast; ring
      have heq2 : (x - (M : ℝ) + (k : ℝ)) + 1 + 1 = (x - (M : ℝ) + (k : ℝ)) + 2 := by
        ring
      rw [heq1, heq2]
      exact hstep
  have hfinal := hind M le_rfl
  simpa using hfinal

end OMA.S_oeis_a398064_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a398064.main :=
  ⟨OMA.S_oeis_a398064_proof.tendsto_S_non_nat, OMA.S_oeis_a398064_proof.tendsto_S_nat⟩
