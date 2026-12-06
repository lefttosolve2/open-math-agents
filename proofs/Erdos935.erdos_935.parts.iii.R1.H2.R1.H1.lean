import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1
import Mathlib

/-!
# Erdos935.erdos_935.parts.iii.R1.H2.R1.H1: integer multiples give the little-o limit

`∏ m ∈ [n, n+2], m = n (n+1) (n+2)`. Given `ε > 0` pick `k + 1 > 1 / ε`; eventually
`(k+1) B ≤ n^3`, so `B / n^3 ≤ 1 / (k+1) < ε`.
-/

namespace OMA.E935H1

lemma prod3 (n : ℕ) : ∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2) := by
  rw [show n + 2 = n + 1 + 1 by rfl, Finset.prod_Icc_succ_top (by omega),
    Finset.prod_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton]

end OMA.E935H1

open OMA.E935H1 in
theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := hA (k + 1) (by omega)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h := hN n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  rw [prod3 n]
  generalize Erdos367.B 2 (n * (n + 1) * (n + 2)) = b at h ⊢
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn3]
  have hc : ((k : ℝ) + 1) * (b : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  rcases (Nat.cast_nonneg b : (0 : ℝ) ≤ b).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith [mul_lt_mul_of_pos_right hk' h0, mul_le_mul_of_nonneg_left hc hε.le]
