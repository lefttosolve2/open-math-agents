import OMAStatements.S_mse_317889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_317889.main := by
  have hup : ∀ n : ℕ, 2 ≤ n → (1 + 1 / (Nat.factorial n : ℝ)) ^ (2 * n) ≤ Real.exp (4 / (n : ℝ)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hf : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfm : (m : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.self_le_factorial m
    have hy0 : (0 : ℝ) ≤ 1 / (Nat.factorial (m + 1) : ℝ) := by positivity
    calc (1 + 1 / (Nat.factorial (m + 1) : ℝ)) ^ (2 * (m + 1))
        ≤ (Real.exp (1 / (Nat.factorial (m + 1) : ℝ))) ^ (2 * (m + 1)) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 / (Nat.factorial (m + 1) : ℝ))]) _
      _ = Real.exp (((2 * (m + 1) : ℕ) : ℝ) * (1 / (Nat.factorial (m + 1) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (4 / ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.exp_le_exp]
          have hF : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
          have key2 : ((2 * (m + 1) : ℕ) : ℝ) * (1 / (Nat.factorial (m + 1) : ℝ)) = 2 / (Nat.factorial m : ℝ) := by
            rw [hf]
            push_cast
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            have hF' := hF.ne'
            first
            | (field_simp; done)
            | (field_simp; ring)
          have key3 : 2 / (Nat.factorial m : ℝ) ≤ 4 / ((m + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hF (by positivity)]
            push_cast
            nlinarith
          rw [key2]
          exact key3
  have h4 : Filter.Tendsto (fun n : ℕ => Real.exp (4 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h5 : Filter.Tendsto (fun n : ℕ => Real.exp (4 / (n : ℝ))) Filter.atTop (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat 4)
    rwa [Real.exp_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards with n
    have h1 : (1 : ℝ) ≤ 1 + 1 / (Nat.factorial n : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (Nat.factorial n : ℝ) := by positivity
      linarith
    exact one_le_pow₀ h1
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn using hup n hn
