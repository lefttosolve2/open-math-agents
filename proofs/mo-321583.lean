import OMAStatements.S_mo_321583

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · -- Case 1: 1 < q
    intro hq1
    have hq_pos : 0 < q := by linarith
    have hr_norm : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos)]
      exact inv_lt_one_of_one_lt₀ hq1
    have heq_term : ∀ n : ℕ+,
        (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) =
          -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      intro n
      have hqn_gt : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq1 n.ne_zero
      have h1 : 1 - q ^ (n : ℕ) ≠ 0 := by linarith
      have hqn_pos : 0 < q ^ (n : ℕ) := by linarith
      have h2 : 1 - q⁻¹ ^ (n : ℕ) ≠ 0 := by
        rw [inv_pow]
        have : (q ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqn_gt
        linarith
      rw [inv_pow, ← neg_div]
      have hqn_ne : q ^ (n : ℕ) ≠ 0 := hqn_pos.ne'
      have h2' : 1 - (q ^ (n : ℕ))⁻¹ ≠ 0 := by
        have : (q ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqn_gt
        linarith
      rw [div_eq_div_iff h1 h2']
      have hinv : (q ^ (n : ℕ))⁻¹ * q ^ (n : ℕ) = 1 := inv_mul_cancel₀ hqn_ne
      have hsub : (q ^ (n : ℕ))⁻¹ * (1 - q ^ (n : ℕ)) = (q ^ (n : ℕ))⁻¹ - 1 := by
        rw [mul_sub, mul_one, hinv]
      calc (n : ℝ) ^ a * (1 - (q ^ (n : ℕ))⁻¹)
          = -(n : ℝ) ^ a * ((q ^ (n : ℕ))⁻¹ - 1) := by ring
        _ = -(n : ℝ) ^ a * ((q ^ (n : ℕ))⁻¹ * (1 - q ^ (n : ℕ))) := by rw [hsub]
        _ = -((n : ℝ) ^ a * (q ^ (n : ℕ))⁻¹) * (1 - q ^ (n : ℕ)) := by ring
    have hsum_r : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) :=
      (summable_norm_pow_mul_geometric_div_one_sub a hr_norm).subtype _
    constructor
    · exact hsum_r.neg.congr fun n => (heq_term n).symm
    · rw [tsum_congr heq_term, tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr_norm a]
  · -- Case 2: 0 < q ∧ q < 1
    intro hq0 hq1
    have hq_norm : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq0]
      exact hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Not summable: each term is ≥ 1, so it doesn't tend to 0
      intro hsum
      have htend := hsum.tendsto_cofinite_zero
      have hev : ∀ᶠ n : ℕ+ in Filter.cofinite, (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) < 1 := by
        have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
        exact htend hmem
      -- Pick some n : ℕ+ where the term < 1 (since ℕ+ is infinite, cofinite is NeBot)
      obtain ⟨n, hn⟩ := hev.exists
      have hqn_pos : 0 < q ^ (n : ℕ) := pow_pos hq0 (n : ℕ)
      have hqn_lt1 : q ^ (n : ℕ) < 1 := pow_lt_one₀ hq0.le hq1 n.ne_zero
      have hden_pos : 0 < 1 - q ^ (n : ℕ) := by linarith
      have hnum_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ a := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.one_le
        exact one_le_pow₀ h1
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      linarith
    · -- Partial sum split
      intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hqn_lt1 : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 hn_pos.ne'
      have hden : 1 - q ^ n ≠ 0 := by linarith
      field_simp [hden]
      ring
    · exact (summable_norm_pow_mul_geometric_div_one_sub a hq_norm).subtype _
    · exact tsum_pow_div_one_sub_eq_tsum_sigma hq_norm a
