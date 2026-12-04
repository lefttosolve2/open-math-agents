import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1.H2 := by
  intro C J
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen 4 (J + 4) C
  filter_upwards [Filter.eventually_ge_atTop (2 ^ m₀)] with m hm
  have hm0pos : 0 < 2 ^ m₀ := by positivity
  have hmpos : m ≠ 0 := by omega
  have hlge : m₀ ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  refine ⟨4 * Nat.log 2 m + (J + 4), by omega, ?_, ?_⟩
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    calc m ^ 3 ≤ (2 ^ (Nat.log 2 m + 1)) ^ 3 :=
          (Nat.pow_lt_pow_left hlt (by norm_num)).le
      _ = 2 ^ (3 * Nat.log 2 m + 3) := by ring
      _ ≤ 2 ^ (4 * Nat.log 2 m + (J + 4)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact (hm₀ (Nat.log 2 m) hlge).trans (Nat.pow_log_le_self 2 hmpos)
