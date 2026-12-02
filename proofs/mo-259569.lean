import OMAStatements.S_mo_259569

open Real in
theorem OMA.Sol259569.sinb {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 4 ≤ sin x ∧ sin x ≤ x := by
  have h := Real.sin_bound (x := x) (by rw [abs_of_pos hx]; exact hx1)
  rw [abs_of_pos hx, abs_le] at h
  have h53 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  have h3 : 0 ≤ x ^ 3 := by positivity
  constructor <;> nlinarith [h.1, h.2]

open Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  set s : ℕ → ℝ := fun N => (2 : ℝ) ^ N * sin (π / 2 ^ N) with hs
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) = s (n + 1) - s n := by
    intro n
    have e : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by
      rw [pow_succ]; field_simp
    simp only [hs]
    rw [e, sin_two_mul, pow_succ]
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) := by
    intro n
    have hx : 0 < π / 2 ^ (n + 1) := by positivity
    have hx' : π / 2 ^ (n + 1) ≤ π := div_le_self pi_pos.le (one_le_pow₀ (by norm_num))
    apply mul_nonneg (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hx.le hx'))
    linarith [cos_le_one (π / 2 ^ (n + 1))]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) * sin (π / 2 ^ (i + 1)) *
      (1 - cos (π / 2 ^ (i + 1))) = s N := by
    intro N
    simp_rw [hterm]
    rw [Finset.sum_range_sub]
    simp [hs]
  simp_rw [hpart]
  -- squeeze
  have hup : ∀ N : ℕ, 2 ≤ N → s N ≤ π := by
    intro N hN
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have hx : 0 < π / 2 ^ N := by positivity
    have h4 : (4 : ℝ) ≤ 2 ^ N := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
    have hx1 : π / 2 ^ N ≤ 1 := by
      rw [div_le_one h2]; linarith [pi_le_four]
    have := (OMA.Sol259569.sinb hx hx1).2
    simp only [hs]
    calc (2 : ℝ) ^ N * sin (π / 2 ^ N) ≤ 2 ^ N * (π / 2 ^ N) := by
          exact mul_le_mul_of_nonneg_left this h2.le
      _ = π := by field_simp
  have hlow : ∀ N : ℕ, 2 ≤ N → π - π ^ 3 / 4 * ((1 : ℝ) / 4) ^ N ≤ s N := by
    intro N hN
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have hx : 0 < π / 2 ^ N := by positivity
    have h4 : (4 : ℝ) ≤ 2 ^ N := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
    have hx1 : π / 2 ^ N ≤ 1 := by
      rw [div_le_one h2]; linarith [pi_le_four]
    have := (OMA.Sol259569.sinb hx hx1).1
    simp only [hs]
    have e : (2 : ℝ) ^ N * (π / 2 ^ N - (π / 2 ^ N) ^ 3 / 4) = π - π ^ 3 / 4 * ((1 : ℝ) / 4) ^ N := by
      have : ((1 : ℝ) / 4) ^ N = 1 / (2 ^ N) ^ 2 := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left this h2.le
  have hlim : Tendsto (fun N : ℕ => π - π ^ 3 / 4 * ((1 : ℝ) / 4) ^ N) atTop (𝓝 π) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 : ℝ) / 4 < 1)).const_mul (π ^ 3 / 4)
    simpa using (tendsto_const_nhds (x := π)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN using hlow N hN
  · filter_upwards [eventually_ge_atTop 2] with N hN using hup N hN
