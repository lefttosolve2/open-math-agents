import OMAStatements.S_arxiv_2507_22381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω a
  have ha : a = Real.sqrt (2 * (n : ℝ) / ω) := rfl
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hasq : a ^ 2 = 2 * (n : ℝ) / ω := by
    rw [ha]; exact Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le ha0 with h0 | hapos
  · -- degenerate case: a = 0, hence n = 0
    have hn : (n : ℝ) = 0 := by
      have h1 : 2 * (n : ℝ) / ω = 0 := by rw [← hasq, ← h0]; norm_num
      rcases div_eq_zero_iff.mp h1 with h | h
      · linarith
      · exact absurd h hω.ne'
    rw [← h0, hn]
    simp
  · have hane : a ≠ 0 := hapos.ne'
    have hkey : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)
        = (ω * a) * Real.sqrt (1 - (z / a) ^ 2) := by
      intro z
      have e : (ω * a) ^ 2 * (1 - (z / a) ^ 2) = ω ^ 2 * a ^ 2 - ω ^ 2 * z ^ 2 := by
        field_simp
      have h1 : 2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2 = (ω * a) ^ 2 * (1 - (z / a) ^ 2) := by
        rw [e, hasq]
        field_simp
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hint : (∫ z in (-a)..a, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2))
        = (ω * a) * (a * (Real.pi / 2)) := by
      simp_rw [hkey]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_div (fun u => Real.sqrt (1 - u ^ 2)) hane]
      rw [neg_div, div_self hane, integral_sqrt_one_sub_sq, smul_eq_mul]
    rw [hint]
    have h2 : ω * a * (a * (Real.pi / 2)) = ω * a ^ 2 * (Real.pi / 2) := by ring
    rw [h2, hasq]
    field_simp
