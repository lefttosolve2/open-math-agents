import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

/-!
# Comparing three iterated logarithms

An integer dyadic logarithm costs at most twice the real logarithm. At the
second and third layers the logarithms turn these factors into additive constants.
-/

-- Credit: @kez999

open Filter

private theorem dyadic_le {n : ℕ} {x : ℝ} (hx : 1 ≤ x) (hn : (n : ℝ) ≤ x) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log x := by
  by_cases hzero : n = 0
  · subst n
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hx)
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hzero
  have h := Real.log_le_log (by positivity) (hp.trans hn)
  rw [Real.log_pow] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.log 2 n))
    (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have t₀ : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t₁ := Real.tendsto_log_atTop.comp t₀
  have t₂ := Real.tendsto_log_atTop.comp t₁
  have t₃ := Real.tendsto_log_atTop.comp t₂
  filter_upwards [t₀.eventually_ge_atTop 1, t₁.eventually_ge_atTop 4,
    t₂.eventually_ge_atTop 4, t₃.eventually_ge_atTop 4] with k hk h₁ h₂ h₃
  change 4 ≤ Real.log (k : ℝ) at h₁
  change 4 ≤ Real.log (Real.log (k : ℝ)) at h₂
  change 4 ≤ Real.log (Real.log (Real.log (k : ℝ))) at h₃
  have d₁ := dyadic_le hk (le_refl (k : ℝ))
  have d₂ := dyadic_le (show 1 ≤ 2 * Real.log (k : ℝ) by linarith) d₁
  rw [Real.log_mul (by norm_num) (by linarith)] at d₂
  have b₂ : (Nat.log 2 (Nat.log 2 k) : ℝ) ≤ 4 * Real.log (Real.log (k : ℝ)) := by
    linarith [Real.log_two_lt_d9]
  have d₃ := dyadic_le (show 1 ≤ 4 * Real.log (Real.log (k : ℝ)) by linarith) b₂
  rw [Real.log_mul (by norm_num) (by linarith)] at d₃
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

