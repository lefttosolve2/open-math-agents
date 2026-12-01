import OMAReductions.R_oeis_a400000_R1
import Mathlib

/-!
# Proof of `oeis-a400000.R1.H1`

Bridge: pick `m` with `1/(m+1) < ε`. Eventually `(m+1) S(n) ≤ (3(m+1)+1) n`, so
`S(n)/n ≤ 3 + 1/(m+1) < 3 + ε` (and `S(n)/n = 0` when `n = 0`).
-/

open Filter in
theorem OMA.solution : OMA.R_oeis_a400000_R1.H1 := by
  intro h a ha ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a ha m] with n hn
  generalize (∑ k ∈ Finset.range n, a k) = S at hn ⊢
  have hR : ((m : ℝ) + 1) * (S : ℝ) ≤ (3 * ((m : ℝ) + 1) + 1) * (n : ℝ) := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
    linarith
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [div_le_iff₀ hnR]
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm' : 1 < ε * ((m : ℝ) + 1) := by
      rw [div_lt_iff₀ hm0] at hm
      linarith
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hm0, mul_le_mul_of_nonneg_right hm'.le hnR.le]
