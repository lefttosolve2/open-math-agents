import OMAStatements.S_oeis_a201227

open OMA.S_oeis_a201227
open Filter

private noncomputable def t : ℝ := Real.sqrt 5

private noncomputable def r : ℝ := 9 + 4 * t

private noncomputable def s : ℝ := 9 - 4 * t

private lemma t_sq : t ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sr : s * r = 1 := by
  unfold s r
  linear_combination -16 * t_sq

private lemma r_gt_one : 1 < r := by
  have ht : 0 ≤ t := Real.sqrt_nonneg 5
  unfold r
  linarith

private lemma s_pos : 0 < s := by
  by_contra! h
  have h' := mul_nonpos_of_nonpos_of_nonneg h (by linarith [r_gt_one] : 0 ≤ r)
  linarith [sr]

private lemma s_lt_one : s < 1 := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_right h (by linarith [r_gt_one] : 0 ≤ r)
  linarith [sr, r_gt_one]

private noncomputable def f (n : ℕ) : ℝ :=
  3375 * (-11 + (2 + t) * r ^ n + (2 - t) * s ^ n)

private lemma power_rec (x : ℝ) (hx : x ^ 2 - 18 * x + 1 = 0) (n : ℕ) :
    x ^ (n + 4) = 19 * x ^ (n + 3) - 19 * x ^ (n + 2) + x ^ (n + 1) := by
  simp only [pow_add]
  linear_combination x ^ n * x * (x - 1) * hx

private lemma f_rec (n : ℕ) :
    f (n + 4) = 19 * f (n + 3) - 19 * f (n + 2) + f (n + 1) := by
  have hr : r ^ 2 - 18 * r + 1 = 0 := by
    unfold r
    linear_combination 16 * t_sq
  have hs : s ^ 2 - 18 * s + 1 = 0 := by
    unfold s
    linear_combination 16 * t_sq
  unfold f
  rw [power_rec r hr n, power_rec s hs n]
  ring

private lemma a_rec (n : ℕ) :
    (a (n + 4) : ℝ) = 19 * (a (n + 3) : ℝ) - 19 * (a (n + 2) : ℝ) +
      (a (n + 1) : ℝ) := by
  rw [a]
  push_cast
  norm_num

private lemma a_eq_f : ∀ n : ℕ, (a (n + 1) : ℝ) = f (n + 1)
  | 0 => by
      change (219375 : ℝ) = f 1
      unfold f r s
      linear_combination -27000 * t_sq
  | 1 => by
      change (4566375 : ℝ) = f 2
      unfold f r s
      linear_combination -702000 * t_sq
  | 2 => by
      change (82569375 : ℝ) = f 3
      unfold f r s
      linear_combination (-3375 * (3672 + 128 * (t ^ 2 + 5))) * t_sq
  | n + 3 => by
      change (a (n + 4) : ℝ) = f (n + 4)
      rw [a_rec, f_rec, a_eq_f (n + 2), a_eq_f (n + 1), a_eq_f n]

private noncomputable def g (n : ℕ) : ℝ :=
  3375 * (-11 * s ^ n + (2 + t) + (2 - t) * (s * s) ^ n)

private lemma g_mul (n : ℕ) : g n * r ^ n = f n := by
  have h₁ : s ^ n * r ^ n = 1 := by rw [← mul_pow, sr, one_pow]
  have h₂ : (s * s) ^ n * r ^ n = s ^ n := by rw [← mul_pow, mul_assoc, sr, mul_one]
  unfold g f
  linear_combination (-3375 * 11) * h₁ + (3375 * (2 - t)) * h₂

private lemma g_limit : Tendsto g atTop (nhds (3375 * (2 + t))) := by
  have hs : |s| < 1 := by simpa only [abs_of_pos s_pos] using s_lt_one
  have hss : |s * s| < 1 := by
    rw [abs_of_pos (mul_pos s_pos s_pos)]
    nlinarith [mul_pos s_pos (sub_pos.mpr s_lt_one), s_lt_one]
  have h₁ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hs
  have h₂ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hss
  unfold g
  simpa using
    (((h₁.const_mul (-11 : ℝ)).add (tendsto_const_nhds (x := 2 + t))).add
      (h₂.const_mul (2 - t))).const_mul (3375 : ℝ)

theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  change Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (nhds r)
  have hc : (3375 * (2 + t) : ℝ) ≠ 0 := by
    have ht : 0 ≤ t := Real.sqrt_nonneg 5
    positivity
  have hshift : Tendsto (fun n : ℕ => g (n + 1)) atTop (nhds (3375 * (2 + t))) :=
    g_limit.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => r * g (n + 1) / g n) atTop (nhds r) := by
    have h := (hshift.const_mul r).div g_limit hc
    rw [mul_div_cancel_right₀ _ hc] at h
    exact h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, a_eq_f (k + 1), a_eq_f k, ← g_mul (k + 1 + 1), ← g_mul (k + 1),
    pow_succ r (k + 1)]
  have hr : r ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith [r_gt_one])
  rw [show g (k + 1 + 1) * (r ^ (k + 1) * r) =
    (r * g (k + 1 + 1)) * r ^ (k + 1) by ring, mul_div_mul_right _ _ hr]
