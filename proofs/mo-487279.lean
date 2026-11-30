import OMAStatements.S_mo_487279

open Filter Finset MeasureTheory OMA.S_mo_487279
open scoped Topology ENNReal

private theorem sumGcd (n k : ℕ) (hn : n ≠ 0) :
    (∑ j ∈ range k, (n.gcd (j + 1) : ℝ)) =
      ∑ d ∈ n.divisors, (d.totient : ℝ) * (k / d : ℕ) := by
  classical
  have h (j : ℕ) : (n.gcd (j + 1) : ℝ) =
      ∑ d ∈ n.divisors, if d ∣ j + 1 then (d.totient : ℝ) else 0 := by
    rw [← sum_filter, ← Nat.cast_sum, ← Nat.sum_totient (n.gcd (j + 1))]
    congr 2
    ext d
    simp [Nat.mem_divisors, hn, Nat.dvd_gcd_iff]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, mul_comm]

private theorem limitAverages (i : ℕ) :
    Tendsto (fun k => averages k i) atTop (𝓝 (gcdMean i)) := by
  simp only [averages, gcdMean, sumGcd _ _ (Nat.succ_ne_zero _), sum_div, mul_div_assoc]
  apply tendsto_finsetSum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have H := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (d : ℝ)⁻¹)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_natCast, Nat.floor_natCast] at H
  simpa only [div_eq_mul_inv] using H.const_mul (d.totient : ℝ)

private theorem weightReal (i : ℕ) : (weight i).toReal = (1 / 2 : ℝ) ^ (i + 1) := by
  simp [weight]

private theorem lawProb : IsProbabilityMeasure law := by
  constructor
  have hg := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have ht : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
    have htot : (1 - 1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 := by norm_num
    simpa only [pow_succ, htot] using hg.mul_right (1 / 2 : ℝ)
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, weight]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ht.summable, ht.tsum_eq]
  simp

private theorem meanBounds (i : ℕ) : 0 ≤ gcdMean i ∧ gcdMean i ≤ (i + 1 : ℕ) := by
  constructor
  · exact sum_nonneg (fun _ _ => by positivity)
  · unfold gcdMean
    calc
      (∑ d ∈ (i + 1).divisors, (d.totient : ℝ) / d) ≤
          ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) := by
        apply sum_le_sum
        intro d hd
        apply div_le_self (by positivity)
        exact_mod_cast Nat.pos_of_mem_divisors hd
      _ = _ := by rw [← Nat.cast_sum, Nat.sum_totient]

private theorem momentsSummable (k : ℕ) :
    Summable (fun i => (weight i).toReal * (i + 1 : ℝ) ^ k) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num)
  simpa [weightReal, mul_comm] using (summable_nat_add_iff 1).2 hg

theorem OMA.solution : type_of% @OMA.S_mo_487279.main := by
  have := lawProb
  have hw (i : ℕ) : weight i ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := measurable_of_countable gcdMean
  have h1 : Summable (fun i => (weight i).toReal * ‖gcdMean i‖) := by
    refine (momentsSummable 1).of_nonneg_of_le (fun _ => by positivity) ?_
    intro i
    rw [Real.norm_of_nonneg (meanBounds i).1, pow_one]
    gcongr
    exact_mod_cast (meanBounds i).2
  have h2 : Summable (fun i => (weight i).toReal * ‖(gcdMean i - mean) ^ 2‖) := by
    have hgeom : Summable (fun i => (weight i).toReal) := by
      simp_rw [weightReal, pow_succ]
      exact (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_right _
    have H := ((momentsSummable 2).mul_left 2).add (hgeom.mul_right (2 * mean ^ 2))
    refine H.of_nonneg_of_le (fun _ => by positivity) ?_
    intro i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hB : gcdMean i ≤ i + 1 := by exact_mod_cast (meanBounds i).2
    have hsq : (gcdMean i - mean) ^ 2 ≤ 2 * (i + 1 : ℝ) ^ 2 + 2 * mean ^ 2 := by
      nlinarith [sq_nonneg (gcdMean i + mean), (meanBounds i).1,
        mul_nonneg (sub_nonneg.mpr hB) (add_nonneg (by positivity : 0 ≤ (i + 1 : ℝ)) (meanBounds i).1)]
    calc
      _ ≤ (weight i).toReal * (2 * (i + 1 : ℝ) ^ 2 + 2 * mean ^ 2) :=
        mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      _ = _ := by ring
  refine ⟨lawProb, ?_, ?_, integrable_sum_dirac hw h1, integral_sum_dirac_eq_tsum hw h1,
    integrable_sum_dirac hw h2, integral_sum_dirac_eq_tsum hw h2⟩
  · exact tendstoInMeasure_of_tendsto_ae (fun k => (measurable_of_countable (averages k)).aestronglyMeasurable)
      (ae_of_all _ limitAverages)
  · ext s hs
    simp [law, Measure.map_apply hm hs, Measure.sum_apply _ hs,
      Measure.sum_apply _ (hm hs), Measure.dirac_apply', hs]
    rfl
