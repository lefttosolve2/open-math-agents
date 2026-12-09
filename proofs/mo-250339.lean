import OMAStatements.S_mo_250339

open OMA.S_mo_250339
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  set c : ℝ := 1 / b with hcdef
  have hbpos : 0 < b := by linarith
  have hcpos : 0 < c := by positivity
  have hc_lt_one : c < 1 := by
    rw [hcdef]
    simpa [one_div] using inv_lt_one_of_one_lt₀ hb
  have hc_nonneg : 0 ≤ c := le_of_lt hcpos
  have hpow_tendsto : Tendsto (fun n : ℕ => c ^ (2 ^ n)) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one |>.comp
      (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) (r := (2 : ℕ)) (by norm_num))
  have hratio : Tendsto (fun n : ℕ =>
      ‖a ^ (n + 1) * c ^ (2 ^ (n + 1))‖ /
      ‖a ^ n * c ^ (2 ^ n)‖) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ =>
      ‖a ^ (n + 1) * c ^ (2 ^ (n + 1))‖ /
      ‖a ^ n * c ^ (2 ^ n)‖) = fun n => a * c ^ (2 ^ n) := by
      funext n
      have h1 : a ^ (n + 1) * c ^ (2 ^ (n + 1)) =
          a * c ^ (2 ^ n) * (a ^ n * c ^ (2 ^ n)) := by
        rw [pow_succ]
        have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := by simp [pow_succ]
        rw [h2, pow_mul]
        ring
      rw [h1]
      have hbase : a ^ n * c ^ (2 ^ n) ≠ 0 := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < a ^ n * c ^ (2 ^ n))]
      rw [abs_of_pos (by positivity :
        0 < a * c ^ (2 ^ n) * (a ^ n * c ^ (2 ^ n)))]
      field_simp [hbase]
    rw [h_eq]
    simpa using tendsto_const_nhds.mul hpow_tendsto
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num) ?_ ?_
  · filter_upwards with n
    positivity
  · convert hratio using 1
