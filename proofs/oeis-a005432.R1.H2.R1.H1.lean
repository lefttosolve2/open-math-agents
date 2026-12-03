import OMAReductions.R_oeis_a005432_R1_H2_R1
import Mathlib

-- Step oeis-a005432.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005432.R1.H2.R1.
-- Glue step: the natural-number power bounds imply the logarithmic upper bound.

open Filter

namespace OMA.P005432

theorem g005432 (a : ℕ → ℕ) :
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)) →
    (∀ b : ℝ, Real.log 2 / 16 < b →
      ∀ᶠ n : ℕ in atTop, Real.log (a n) / (n : ℝ) ^ 2 < b) := by
  intro h b hb
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb0 : 0 < b := lt_trans (div_pos hl (by norm_num)) hb
  have hd0 : 0 < b - Real.log 2 / 16 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / (16 * (b - Real.log 2 / 16)))
  have hkr : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkr
    omega
  obtain ⟨N, hN⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hpos]
  rcases Nat.eq_zero_or_pos (a n) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_pos hb0 hpos
  · have key := hN n hnN
    have hcast : ((a n : ℝ)) ^ (16 * k) ≤ (2 : ℝ) ^ ((k + 1) * n ^ 2) := by exact_mod_cast key
    have ha : (0 : ℝ) < a n := by exact_mod_cast h0
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hk' : Real.log 2 < k * (16 * (b - Real.log 2 / 16)) := by
      rwa [div_lt_iff₀ (by positivity)] at hk
    have h2 : (n : ℝ) ^ 2 * Real.log 2 < (n : ℝ) ^ 2 * (k * (16 * (b - Real.log 2 / 16))) :=
      mul_lt_mul_of_pos_left hk' hpos
    have h3 : (16 * k : ℝ) * Real.log (a n) < (16 * k : ℝ) * (b * (n : ℝ) ^ 2) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h3 (by positivity)

end OMA.P005432

theorem OMA.solution : OMA.R_oeis_a005432_R1_H2_R1.H1 := by
  intro h
  exact OMA.P005432.g005432 OMA.S_oeis_a005432.a h
