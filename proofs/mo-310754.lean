import OMAStatements.S_mo_310754

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 h0 _h1 hrec ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro h
    subst h
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hr_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hr_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
  have hbase1 : X (m + 1 + 1) = 2 * Real.sqrt α := by
    have h := hrec m
    rw [hk] at h
    have hsub : (2 : ℝ) - 2 = 0 := by ring
    rw [hsub] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero] at h
    rw [h, Real.sqrt_mul hα0.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hpair : ∀ n : ℕ,
      X (m + 1 + n) = 2 * Real.sqrt α ^ n ∧
      X (m + 1 + (n + 1)) = 2 * Real.sqrt α ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hk
      · simpa [pow_one] using hbase1
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (m + 1 + n)
      have hidx1 : m + 1 + n + 1 = m + 1 + (n + 1) := by omega
      have hidx2 : m + 1 + n + 2 = m + 1 + (n + 1 + 1) := by omega
      rw [hidx1, hidx2] at h
      have hdiff : X (m + 1 + (n + 1)) ^ 2 - α * X (m + 1 + n) ^ 2 = 0 := by
        rw [ih.1, ih.2]
        have hpow : (Real.sqrt α ^ (n + 1)) ^ 2 = α * (Real.sqrt α ^ n) ^ 2 := by
          rw [pow_succ (Real.sqrt α) n, mul_pow, hr_sq, mul_comm]
        calc
          (2 * Real.sqrt α ^ (n + 1)) ^ 2 - α * (2 * Real.sqrt α ^ n) ^ 2
              = 4 * (Real.sqrt α ^ (n + 1)) ^ 2 - 4 * (α * (Real.sqrt α ^ n) ^ 2) := by ring
          _ = 0 := by rw [hpow]; ring
      rw [hdiff] at h
      simp only [zero_mul, zero_div, add_zero] at h
      rw [h, ih.2, Real.sqrt_mul hα0.le,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt α ^ (n + 1))]
      rw [pow_succ]
      ring
  have hshift : Filter.Tendsto (fun n : ℕ => X (n + (m + 1))) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => X (n + (m + 1))) = fun n : ℕ => 2 * Real.sqrt α ^ n := by
      ext n
      rw [Nat.add_comm]
      exact (hpair n).1
    rw [heq]
    have hr_lt : Real.sqrt α < 1 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      simpa using hα1
    have hpow : Filter.Tendsto (fun n : ℕ => Real.sqrt α ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
    simpa using hpow.const_mul (2 : ℝ)
  exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).mp hshift
