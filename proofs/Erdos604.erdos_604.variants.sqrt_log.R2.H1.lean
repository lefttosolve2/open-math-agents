import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R2
import Mathlib

/-! Step H1 of Erdos604.erdos_604.variants.sqrt_log.R2: from n ^ 2 ≤ C ^ 2 * g n ^ 2 * Nat.log 2 n
and Nat.log 2 n ≤ log n / log 2 ≤ 2 * log n we get n ^ 2 ≤ (2 * C * g n * sqrt (log n)) ^ 2,
hence n / sqrt (log n) ≤ 2 * C * g n for n ≥ 2. -/

namespace E604R2H1

lemma bridge (g : ℕ → ℕ) (C N₀ : ℕ)
    (h : ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * g n ^ 2 * Nat.log 2 n) :
    (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt) =O[Filter.atTop] (fun n : ℕ => (g n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog
  have hs2 : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog.le
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
      exact_mod_cast Real.natLog_le_logb n 2
    have h2 : Real.logb 2 n = Real.log (n : ℝ) / Real.log 2 := by
      simp [Real.logb]
    have h3 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h4 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hcast : ((n : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 * ((Nat.log 2 n : ℕ) : ℝ) := by
    exact_mod_cast h n hn
  have hCg : (0 : ℝ) ≤ (C : ℝ) ^ 2 * (g n : ℝ) ^ 2 := by positivity
  have hsq : ((n : ℝ)) ^ 2 ≤ (2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
    have e : (2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2
        = 4 * ((C : ℝ) ^ 2 * (g n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      rw [mul_pow, hs2]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hL hCg, mul_nonneg hCg hlog.le]
  have hnn : (0 : ℝ) ≤ 2 * (C : ℝ) * (g n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
  have hle := le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hnn hsq
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
    div_le_iff₀ hs]
  linarith

end E604R2H1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2.H1 := by
  rintro ⟨C, N₀, h⟩
  exact E604R2H1.bridge Erdos604.pinnedDistinctDistances C N₀ h
