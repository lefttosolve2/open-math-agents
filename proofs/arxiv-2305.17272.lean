import OMAStatements.S_arxiv_2305_17272

open Filter Real
open scoped Topology

private theorem midpoint_gamma {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1 / 2) ^ 2 ≤ x * Gamma x ^ 2 := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (a := 1 / 2) (b := 1 / 2) hx (show 0 < x + 1 by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring,
    ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  have hh := mul_le_mul h h (Gamma_pos_of_pos (by positivity)).le (by positivity)
  rw [← pow_two, ← pow_two, mul_pow, sq_sqrt (Gamma_pos_of_pos hx).le,
    sq_sqrt (Gamma_pos_of_pos (show 0 < x + 1 by positivity)).le,
    Gamma_add_one hx.ne'] at hh
  nlinarith

private theorem ratio_bounds {x : ℝ} (hx : 0 < x) :
    x - 1 / 2 ≤ (Gamma (x + 1 / 2) / Gamma x) ^ 2 ∧
    (Gamma (x + 1 / 2) / Gamma x) ^ 2 ≤ x := by
  have hg := Gamma_pos_of_pos hx
  have hx' : 0 < x + 1 / 2 := by positivity
  have h := midpoint_gamma hx'
  rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring,
    Gamma_add_one hx.ne', mul_pow] at h
  constructor
  · rw [div_pow, le_div_iff₀ (by positivity : 0 < Gamma x ^ 2)]
    apply le_of_mul_le_mul_left _ hx'
    calc
      (x + 1 / 2) * ((x - 1 / 2) * Gamma x ^ 2) ≤ x ^ 2 * Gamma x ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ _ := h
  · rw [div_pow, div_le_iff₀ (by positivity : 0 < Gamma x ^ 2)]
    exact midpoint_gamma hx

private noncomputable def rat (n : ℕ) : ℝ :=
    Gamma (((n : ℝ) + 1) / 2 + 1 / 2) / Gamma (((n : ℝ) + 1) / 2) /
      √(2 * (n : ℝ))

private theorem rat_nonneg (n : ℕ) : 0 ≤ rat n := by
  unfold rat
  positivity

private theorem rat_limit : Tendsto rat atTop (𝓝 (1 / 2)) := by
  have hb : Tendsto (fun n : ℕ => (1 / 4 : ℝ) + (1 / 4) * (n : ℝ)⁻¹)
      atTop (𝓝 (1 / 4)) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (h.const_mul (1 / 4 : ℝ))
  have hh : Tendsto (fun n => rat n ^ 2) atTop (𝓝 (1 / 4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hp : 0 < (n : ℝ) := by exact_mod_cast hn
      have h := (ratio_bounds (x := ((n : ℝ) + 1) / 2) (by positivity)).1
      dsimp [rat]
      rw [div_pow, sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hp : 0 < (n : ℝ) := by exact_mod_cast hn
      have h := (ratio_bounds (x := ((n : ℝ) + 1) / 2) (by positivity)).2
      dsimp [rat]
      rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      have hn0 : (n : ℝ) ≠ 0 := hp.ne'
      calc
        _ ≤ ((n : ℝ) + 1) / 2 := h
        _ = _ := by field_simp <;> ring
  have hs := hh.sqrt
  rw [show √(1 / 4 : ℝ) = 1 / 2 by
    rw [← sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num] at hs
  exact hs.congr (fun n => sqrt_sq (rat_nonneg n))

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17272.main := by
  have hlim := (rat_limit.const_mul (4 * √Real.pi)).div
    Stirling.tendsto_stirlingSeq_sqrt_pi (by positivity : √Real.pi ≠ 0)
  rw [show 4 * √Real.pi * (1 / 2) / √Real.pi = 2 by
    field_simp <;> norm_num] at hlim
  have hs := hlim.sqrt
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := ((n : ℝ) + 1) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hg := Gamma_pos_of_pos hx
  have hg' := Gamma_pos_of_pos (show 0 < x + 1 / 2 by positivity)
  have hd := Gamma_mul_Gamma_add_half_of_pos hx
  rw [show 2 * x = (n : ℝ) + 1 by dsimp [x]; ring,
    Gamma_nat_eq_factorial,
    show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring,
    rpow_neg (by norm_num), rpow_natCast] at hd
  have hpw : (((n : ℝ) / (2 * exp 1)) ^ ((n : ℝ) / 2)) ^ (2 : ℕ) =
      ((n : ℝ) / exp 1) ^ n / (2 : ℝ) ^ n := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n by push_cast; ring,
      rpow_natCast, show (n : ℝ) / (2 * exp 1) = ((n : ℝ) / exp 1) / 2 by ring,
      div_pow]
  change √(4 * √Real.pi * rat n / Stirling.stirlingSeq n) =
    √(4 * Real.pi) * ((n : ℝ) / (2 * exp 1)) ^ ((n : ℝ) / 2) / Gamma x
  rw [← sqrt_sq (show 0 ≤ √(4 * Real.pi) *
    ((n : ℝ) / (2 * exp 1)) ^ ((n : ℝ) / 2) / Gamma x by positivity)]
  congr 1
  rw [div_pow, mul_pow, sq_sqrt (by positivity), hpw]
  unfold rat Stirling.stirlingSeq
  change 4 * √Real.pi * (Gamma (x + 1 / 2) / Gamma x / √(2 * (n : ℝ))) /
    ((n.factorial : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n)) = _
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hpi := sq_sqrt Real.pi_pos.le
  have he : 0 < ((n : ℝ) / exp 1) ^ n := by positivity
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hd' : Gamma x * Gamma (x + 1 / 2) * (2 : ℝ) ^ n =
      (n.factorial : ℝ) * √Real.pi := by
    rw [hd]
    field_simp
  field_simp
  rw [show (x * 2 + 1) / 2 = x + 1 / 2 by ring]
  linear_combination √Real.pi * hd' + (n.factorial : ℝ) * hpi
