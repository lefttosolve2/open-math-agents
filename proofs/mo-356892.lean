import OMAStatements.S_mo_356892

open OMA.S_mo_356892

namespace OMA.P_mo_356892

open Filter Set
open scoped Topology

theorem factor_pos (b : Bool) : 0 < factor b := by
  unfold factor; split <;> norm_num

theorem factor_le (b : Bool) : factor b ≤ 1 / 2 := by
  unfold factor; split <;> norm_num

theorem run_nonneg (c : ℕ → Bool) (r : ℝ) (hr : 0 ≤ r) : ∀ n, 0 ≤ run c r n
  | 0 => hr
  | n + 1 => mul_nonneg (factor_pos _).le (run_nonneg c r hr n)

theorem run_pos (c : ℕ → Bool) (r : ℝ) (hr : 0 < r) : ∀ n, 0 < run c r n
  | 0 => hr
  | n + 1 => mul_pos (factor_pos _) (run_pos c r hr n)

theorem run_le (c : ℕ → Bool) (r : ℝ) (hr : 0 ≤ r) : ∀ n, run c r n ≤ (1 / 2 : ℝ) ^ n * r
  | 0 => by simp [run]
  | n + 1 => by
    have h1 := run_le c r hr n
    have h0 := run_nonneg c r hr n
    calc run c r (n + 1) = factor (c n) * run c r n := rfl
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * r) := mul_le_mul (factor_le _) h1 h0 (by norm_num)
      _ = (1 / 2 : ℝ) ^ (n + 1) * r := by ring

end OMA.P_mo_356892

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro c r hr
  obtain ⟨hr0, hr1⟩ := hr
  refine ⟨fun n => ⟨OMA.P_mo_356892.run_nonneg c r hr0 n, ?_⟩, ?_, fun h n => OMA.P_mo_356892.run_pos c r h n⟩
  · have h1 := OMA.P_mo_356892.run_le c r hr0 n
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  · have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const r
    exact squeeze_zero (OMA.P_mo_356892.run_nonneg c r hr0) (OMA.P_mo_356892.run_le c r hr0) ht
