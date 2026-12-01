import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2
import Mathlib

/-!
# Proof of `Erdos626.erdos_626.variants.h_odd_conjecture.R2.H1`

Bridge: taking logarithms of the two integer bounds gives
`2/(m+1) - 1/k ≤ log h / log n ≤ 2/(m+1) + 1/k` for large `n`, hence the limit.
-/

namespace E626Bridge

lemma squeeze (a b L x : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (r1 : 2 * a * L ≤ a * b * (x * L) + b * L) (r2 : a * b * (x * L) ≤ (2 * a + b) * L) :
    |x - 2 / b| ≤ 1 / a := by
  have s1 : 2 * a - b ≤ a * b * x := by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc hL; nlinarith
  have s2 : a * b * x ≤ 2 * a + b := by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc hL; nlinarith
  have hab : 0 < a * b := mul_pos ha hb
  have e : x - 2 / b = (a * b * x - 2 * a) / (a * b) := by field_simp
  have e2 : 1 / a = b / (a * b) := by field_simp
  rw [e, e2, abs_div, abs_of_pos hab, div_le_div_iff_of_pos_right hab, abs_le]
  constructor <;> linarith

end E626Bridge

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 := by
  intro h m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h m hm (k+1) (Nat.succ_pos k)
  refine ⟨max N 2, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_of_max_le_left hn)
  have hn2' : 2 ≤ n := le_of_max_le_right hn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn2'
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hH : 0 < Erdos626.h m n := by
    rcases Nat.eq_zero_or_pos (Erdos626.h m n) with h0 | h0
    · rw [h0, zero_pow (by positivity), zero_mul] at h1
      have : 0 < n ^ (2*(k+1)) := by positivity
      omega
    · exact h0
  have hHr : (0:ℝ) < Erdos626.h m n := by exact_mod_cast hH
  have hnr : (0:ℝ) < n := by linarith
  have r1 := Real.log_le_log (by positivity)
    (show ((n ^ (2*(k+1)) : ℕ):ℝ) ≤ ((Erdos626.h m n ^ ((k+1)*(m+1)) * n^(m+1) : ℕ) : ℝ) by
      exact_mod_cast h1)
  have r2 := Real.log_le_log (by positivity)
    (show ((Erdos626.h m n ^ ((k+1)*(m+1)) : ℕ) : ℝ) ≤ ((n ^ (2*(k+1) + (m+1)) : ℕ):ℝ) by
      exact_mod_cast h2)
  push_cast at r1 r2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at r1
  rw [Real.log_pow, Real.log_pow] at r2
  push_cast at r1 r2
  have key := E626Bridge.squeeze ((k:ℝ)+1) ((m:ℝ)+1) (Real.log n)
    (Real.log (Erdos626.h m n) / Real.log n) (by positivity) (by positivity) hL
    (by rw [div_mul_cancel₀ _ hL.ne']; nlinarith)
    (by rw [div_mul_cancel₀ _ hL.ne']; nlinarith)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt key hk
