import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1
import Mathlib

/-- A polynomial in `m` is eventually at most `2 ^ m`. -/
theorem OMAGen.gen (a b C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, (a * m + b) ^ C ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((a : ℝ) + b + 1) ^ C := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2 : (a * m + b) ^ C ≤ ((a + b + 1) * m) ^ C := Nat.pow_le_pow_left (by nlinarith) C
  have h3 : ((((a : ℝ) + b + 1) * m) ^ C : ℝ) ≤ 2 ^ m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    rw [mul_pow]
    linarith
  exact h2.trans (by exact_mod_cast h3)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1.H2 := by
  intro C T
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen 5 (5 + T) C
  filter_upwards [Filter.eventually_ge_atTop (2 ^ m₀)] with j hj
  have hj0pos : 0 < 2 ^ m₀ := by positivity
  have hjpos : j ≠ 0 := by omega
  have hlge : m₀ ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  let l := Nat.log 2 j
  refine ⟨5 * (l + 1) + T, by omega, ?_, ?_⟩
  · have hs : 5 * (l + 1) + T = 5 * l + (5 + T) := by ring
    rw [hs]
    exact (hm₀ l hlge).trans (by dsimp [l]; exact Nat.pow_log_le_self 2 hjpos)
  · have hlt : j < 2 ^ (l + 1) := by
      dsimp [l]
      exact Nat.lt_pow_succ_log_self (by norm_num) j
    calc j ^ 4 < (2 ^ (l + 1)) ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
      _ = 2 ^ (4 * (l + 1)) := by ring
      _ < 2 ^ (5 * (l + 1) + T) := Nat.pow_lt_pow_right (by norm_num) (by omega)
