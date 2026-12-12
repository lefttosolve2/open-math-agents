import OMAStatements.S_mse_320685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_320685.main := by
  have key : ∀ m : ℕ, Nat.factorial (m + 1) ≤ (m + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]
      calc (k + 1 + 1) * Nat.factorial (k + 1) ≤ (k + 1 + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (k + 1 + 1) * (k + 1 + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        _ = (k + 1 + 1) ^ (k + 1) := by ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat
  · exact Filter.Eventually.of_forall (fun n => by
      show (0 : ℝ) ≤ (Nat.factorial n : ℝ) / (n : ℝ) ^ n
      positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤ 1 / ((m + 1 : ℕ) : ℝ)
    have h1 : (Nat.factorial (m + 1) : ℝ) ≤ ((m : ℝ) + 1) ^ m := by exact_mod_cast key m
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) hpos]
    calc (Nat.factorial (m + 1) : ℝ) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ m * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 * ((m : ℝ) + 1) ^ (m + 1) := by ring
