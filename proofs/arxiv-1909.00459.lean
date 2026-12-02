import OMAStatements.S_arxiv_1909_00459
import Mathlib

namespace OMA.S_arxiv_1909_00459

lemma disproof_aux : ¬ (∀ p : ℝ, 0 < p → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    f p (x + y) ≤ 2 * (1 + Real.log 2 ^ p) * (f p x + f p y)) := by
  intro h
  have h10 := h 10 (by norm_num) 2 2 (by norm_num) (by norm_num)
  have hlog_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_lt : Real.log 2 < (0.7 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  have hposLog2 : Real.posLog 2 = Real.log 2 := by
    change max 0 (Real.log 2) = Real.log 2
    exact max_eq_right (by linarith)
  have hlog4 : Real.log (2 + 2) = 2 * Real.log 2 := by
    have h4 : (2 : ℝ) + 2 = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hposLog4 : Real.posLog (2 + 2) = 2 * Real.log 2 := by
    change max 0 (Real.log (2 + 2)) = 2 * Real.log 2
    rw [hlog4]
    exact max_eq_right (by linarith)
  have hrpow10 : ∀ t : ℝ, t ^ (10 : ℝ) = t ^ (10 : ℕ) := fun t => Real.rpow_natCast t 10
  have h_small : Real.log 2 ^ (10 : ℝ) < 1 := by
    rw [hrpow10]
    have : Real.log 2 ^ (10 : ℕ) ≤ (0.7 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by linarith) (by linarith) 10
    norm_num at this
    linarith
  have h_big : (24 : ℝ) < (2 * Real.log 2) ^ (10 : ℝ) := by
    rw [hrpow10]
    have : (1.38 : ℝ) ^ (10 : ℕ) ≤ (2 * Real.log 2) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 10
    norm_num at this
    linarith
  simp only [f, hposLog2, hposLog4] at h10
  have hrhs : 2 * (1 + Real.log 2 ^ (10 : ℝ)) *
      ((1 + Real.log 2 ^ (10 : ℝ)) * 2 + (1 + Real.log 2 ^ (10 : ℝ)) * 2) < 32 := by
    have h0 : 0 ≤ Real.log 2 ^ (10 : ℝ) := by
      rw [hrpow10]
      positivity
    have h1 : 1 + Real.log 2 ^ (10 : ℝ) < 2 := by linarith
    have h2 : 0 < 1 + Real.log 2 ^ (10 : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one h0
    have h3 : (1 + Real.log 2 ^ (10 : ℝ)) * (1 + Real.log 2 ^ (10 : ℝ)) < 2 * 2 :=
      mul_lt_mul h1 h1.le h2 (by norm_num)
    calc 2 * (1 + Real.log 2 ^ (10 : ℝ)) *
          ((1 + Real.log 2 ^ (10 : ℝ)) * 2 + (1 + Real.log 2 ^ (10 : ℝ)) * 2)
        = 8 * ((1 + Real.log 2 ^ (10 : ℝ)) * (1 + Real.log 2 ^ (10 : ℝ))) := by ring
      _ < 8 * (2 * 2) := by linarith
      _ = 32 := by norm_num
  have hlhs : 100 < (1 + (2 * Real.log 2) ^ (10 : ℝ)) * (2 + 2) := by
    nlinarith
  linarith

end OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := OMA.S_arxiv_1909_00459.disproof_aux
