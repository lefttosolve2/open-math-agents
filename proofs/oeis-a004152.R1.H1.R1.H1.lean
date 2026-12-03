import OMAReductions.R_oeis_a004152_R1_H1_R1
import Mathlib

-- Step oeis-a004152.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a004152.R1.H1.R1.
-- Glue step: the natural-number discrepancy bound implies the real logarithmic bound.

open Filter

namespace OMA.P004152

theorem natlog_mul_log_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
  have h1 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h' : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
  have h2 := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow] at h2

theorem g004152 (a L v : ℕ → ℕ) :
    (∃ K N : ℕ, ∀ n : ℕ, N ≤ n → 2 * a n + 9 * v n ≤ 9 * L n + K * Nat.log 2 n) →
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) - 9 / 2 * ((L n : ℝ) - v n) ≤ C * Real.log (n : ℝ)) := by
  rintro ⟨K, N, hN⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K / (2 * Real.log 2), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hcast : (2 * a n + 9 * v n : ℝ) ≤ 9 * L n + K * Nat.log 2 n := by
    exact_mod_cast hN n hnN
  have hlog := natlog_mul_log_le n hn1
  rw [show (K : ℝ) / (2 * Real.log 2) * Real.log n = K * Real.log n / (2 * Real.log 2) by ring,
    le_div_iff₀ (by positivity)]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_le_mul_of_nonneg_right hcast hl.le, mul_le_mul_of_nonneg_left hlog hK]

end OMA.P004152

theorem OMA.solution : OMA.R_oeis_a004152_R1_H1_R1.H1 := by
  intro h
  exact OMA.P004152.g004152 OMA.S_oeis_a004152.a (fun n => (Nat.digits 10 n.factorial).length)
    (fun n => padicValNat 5 n.factorial) h
