import OMAStatements.S_mo_250339
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  let q : ℝ := 1 / b
  have hbpos : 0 < b := by linarith
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ hbpos).2
    linarith
  have hpow2 : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hqp : Tendsto (fun n : ℕ => q ^ (2 ^ n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hpow2
  have hsmall : ∀ᶠ n : ℕ in atTop, a * q ^ (2 ^ n) ≤ 1 / 2 := by
    have h : Tendsto (fun n : ℕ => a * q ^ (2 ^ n)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hqp
    exact h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hid (n : ℕ) :
      a ^ (n + 1) * q ^ (2 ^ (n + 1)) =
      (a ^ n * q ^ (2 ^ n)) * (a * q ^ (2 ^ n)) := by
    rw [pow_succ, show (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by
       rw [pow_succ]; omega, pow_add]
    ring
  have hsummable : Summable (fun i : ℕ => a ^ i * q ^ (2 ^ i)) := by
    apply summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hnonneg : 0 ≤ a ^ n * q ^ (2 ^ n) := by positivity
    have hnonneg' : 0 ≤ a ^ (n+1) * q ^ (2 ^ (n+1)) := by positivity
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hnonneg', hid]
    nlinarith [mul_le_mul_of_nonneg_left hn hnonneg]
  simpa [q] using hsummable
