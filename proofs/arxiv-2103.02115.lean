import OMAStatements.S_arxiv_2103_02115

open OMA.S_arxiv_2103_02115

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hn1_nat : 1 ≤ n := by
    have h1 : (0 : ℤ) < 4 * (n : ℤ) := lt_of_le_of_lt (sq_nonneg t) ht
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdisc_pos : (0 : ℝ) < 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have htR : ((t : ℝ) ^ 2) < 4 * (n : ℝ) := by exact_mod_cast ht
    linarith
  set u := quadraticRoot t n 1
  set v := quadraticRoot t n (-1)
  have huv_ne : u - v ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.zero_im, u, v, quadraticRoot, one_mul, neg_mul] at him
    have hsq : 0 < Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) := Real.sqrt_pos.2 hdisc_pos
    linarith
  have hnorm_u : ‖u‖ = Real.sqrt (n : ℝ) := by
    have hnsq : Complex.normSq u = (n : ℝ) := by
      simp only [u, quadraticRoot, Complex.normSq_apply, one_mul]
      have hsq : Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) =
          4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.mul_self_sqrt hdisc_pos.le
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg u), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm_v : ‖v‖ = Real.sqrt (n : ℝ) := by
    have hnsq : Complex.normSq v = (n : ℝ) := by
      simp only [v, quadraticRoot, Complex.normSq_apply, neg_mul, one_mul]
      have hsq : Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) =
          4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.mul_self_sqrt hdisc_pos.le
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg v), ← Complex.normSq_eq_norm_sq, hnsq]
  have hgeom : (u ^ (k - 1) - v ^ (k - 1)) / (u - v) =
      ∑ j ∈ Finset.range (k - 1), u ^ j * v ^ (k - 1 - 1 - j) := by
    rw [div_eq_iff huv_ne]
    simpa [mul_comm] using (geom_sum₂_mul u v (k - 1)).symm
  have hnorm_le : ‖traceFactor k t n‖ ≤ ((k - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ (k - 2) := by
    unfold traceFactor
    change ‖(u ^ (k - 1) - v ^ (k - 1)) / (u - v)‖ ≤ _
    rw [hgeom]
    calc
      ‖∑ j ∈ Finset.range (k - 1), u ^ j * v ^ (k - 1 - 1 - j)‖
          ≤ ∑ j ∈ Finset.range (k - 1), ‖u ^ j * v ^ (k - 1 - 1 - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k - 1), (Real.sqrt (n : ℝ)) ^ (k - 2) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_lt : j < k - 1 := Finset.mem_range.1 hj
            rw [norm_mul, norm_pow, norm_pow, hnorm_u, hnorm_v, ← pow_add]
            congr 1; omega
      _ = ((k - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ (k - 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
    simpa using Real.sqrt_le_sqrt hn1
  have hrpow_eq : (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) =
      (2 * Real.sqrt (n : ℝ)) ^ (k - 1) := by
    have h4n : 4 * (n : ℝ) = (2 * Real.sqrt (n : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [h4n, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (((k : ℝ) - 1) / 2) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring,
      Real.rpow_natCast]
  rw [hrpow_eq, mul_pow]
  have hpow_le : (Real.sqrt (n : ℝ)) ^ (k - 2) ≤ (Real.sqrt (n : ℝ)) ^ (k - 1) :=
    pow_le_pow_right₀ hsqrt_ge1 (by omega)
  have hk_lt : ((k - 1 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ (k - 1) := by
    have hnat : k - 1 < 2 * 2 ^ (k - 1) := by
      have h1 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      omega
    exact_mod_cast hnat
  have hsqrt_pow_pos : 0 < (Real.sqrt (n : ℝ)) ^ (k - 1) := pow_pos (Real.sqrt_pos.2 hn_pos) _
  have h1 : ((k - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ (k - 2) ≤
      ((k - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  have h2 : ((k - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ (k - 1) <
      (2 * (2 : ℝ) ^ (k - 1)) * (Real.sqrt (n : ℝ)) ^ (k - 1) :=
    mul_lt_mul_of_pos_right hk_lt hsqrt_pow_pos
  linarith
