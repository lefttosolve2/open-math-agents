import OMAStatements.S_mo_284976

open Filter
open scoped BigOperators Topology

private theorem radicalProduct {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    Tendsto (fun n : ℕ =>
      ∏ k ∈ Finset.range n, (Real.sqrt (1 + t ^ (2 ^ k : ℕ)))⁻¹)
      atTop (𝓝 (Real.sqrt (1 - t))) := by
  have hpos (n : ℕ) : 0 < 1 - t ^ (2 ^ n : ℕ) :=
    sub_pos.mpr (pow_lt_one₀ ht ht1 (by positivity))
  have hfinite (n : ℕ) :
      (∏ k ∈ Finset.range n, (Real.sqrt (1 + t ^ (2 ^ k : ℕ)))⁻¹) =
      Real.sqrt ((1 - t) / (1 - t ^ (2 ^ n : ℕ))) := by
    induction n with
    | zero => simp [(sub_pos.mpr ht1).ne.symm]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Real.sqrt_inv, ← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr ht1.le) (hpos n).le)]
      congr 1
      rw [pow_succ, pow_mul]
      have hp : 0 < 1 + t ^ (2 ^ n : ℕ) := by positivity
      have hq := hpos (n + 1)
      rw [pow_succ, pow_mul] at hq
      field_simp [hp.ne', (hpos n).ne', hq.ne'] <;> ring
  simp_rw [hfinite]
  have hp : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht1).comp hp
  have hd : Tendsto (fun n : ℕ => 1 - t ^ (2 ^ n : ℕ)) atTop (𝓝 1) := by
    simpa using hz.const_sub 1
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto ((1 - t) / 1)).comp
    (tendsto_const_nhds.div hd one_ne_zero)

theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  let m : ℤ := ⌊(x + Real.pi / 2) / Real.pi⌋
  let y : ℝ := x - (m : ℝ) * Real.pi
  have hy₁ : -(Real.pi / 2) ≤ y := by
    have h := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((x + Real.pi / 2) / Real.pi))
    dsimp [y, m]
    linarith
  have hy₂ : y < Real.pi / 2 := by
    have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((x + Real.pi / 2) / Real.pi))
    dsimp [y, m]
    linarith
  have hcy := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hy₁ hy₂.le
  have hx : Real.cos x = (-1 : ℝ) ^ m * Real.cos y := by
    convert Real.cos_add_int_mul_pi y m using 1
    congr 1
    dsimp [y]
    ring
  have hm : |(-1 : ℝ) ^ m| = 1 := by rw [abs_zpow]; simp
  have habs : |Real.cos x| = Real.cos y := by
    rw [hx, abs_mul, hm, one_mul, abs_of_nonneg hcy]
  change Tendsto (fun n : ℕ => (-1 : ℝ) ^ m * _) atTop (𝓝 (Real.cos x))
  by_cases hz : Real.cos x = 0
  · have ht : Real.sin x ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    simp only [ht, one_pow, Finset.prod_const, Finset.card_range, hz]
    have hq : (Real.sqrt 2)⁻¹ < 1 := by
      apply (inv_lt_one₀ (by positivity)).2
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul
      ((-1 : ℝ) ^ m)
  · have ht : Real.sin x ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_ne_zero hz]
    have hc : Real.sqrt (1 - Real.sin x ^ 2) = Real.cos y := by
      calc
        _ = Real.sqrt (Real.cos x ^ 2) := by congr 1; nlinarith [Real.sin_sq_add_cos_sq x]
        _ = |Real.cos x| := Real.sqrt_sq_eq_abs _
        _ = _ := habs
    simpa only [hc, ← hx] using (radicalProduct (sq_nonneg _) ht).const_mul ((-1 : ℝ) ^ m)
