import OMAStatements.S_mse_482518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482518.main := by
  have hN : ∀ x : ℝ, x ≠ 1 → x ≠ 5 / 3 → (x - 2) * (x - 5) = (x / (3 * x - 5) - 2 / (x - 1)) * ((3 * x - 5) * (x - 1)) := by
    intro x h1 h2
    have a : 3 * x - 5 ≠ 0 := by intro h; apply h2; linarith
    have b : x - 1 ≠ 0 := sub_ne_zero.mpr h1
    have e1 : x / (3 * x - 5) * ((3 * x - 5) * (x - 1)) = x * (x - 1) := by rw [← mul_assoc, div_mul_cancel₀ x a]
    have e2 : 2 / (x - 1) * ((3 * x - 5) * (x - 1)) = 2 * (3 * x - 5) := by rw [mul_comm (3 * x - 5) (x - 1), ← mul_assoc, div_mul_cancel₀ 2 b]
    linear_combination e2 - e1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h⟩
    have e := hN x h1 h2
    have hq : x / (3 * x - 5) - 2 / (x - 1) ≤ 0 := by linarith
    generalize x / (3 * x - 5) - 2 / (x - 1) = q at e hq
    rcases lt_or_gt_of_ne h1 with hx | hx
    · exfalso
      nlinarith [mul_nonneg (neg_nonneg.mpr hq) (mul_pos (by linarith : (0 : ℝ) < 5 - 3 * x) (by linarith : (0 : ℝ) < 1 - x)).le, mul_pos (by linarith : (0 : ℝ) < 2 - x) (by linarith : (0 : ℝ) < 5 - x)]
    · rcases lt_or_gt_of_ne h2 with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · have hN0 : (x - 2) * (x - 5) ≤ 0 := by
          nlinarith [mul_nonneg (neg_nonneg.mpr hq) (mul_pos (by linarith : (0 : ℝ) < 3 * x - 5) (by linarith : (0 : ℝ) < x - 1)).le]
        refine Or.inr ⟨?_, ?_⟩
        · by_contra hc
          push_neg at hc
          nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 - x) (by linarith : (0 : ℝ) < 5 - x)]
        · by_contra hc
          push_neg at hc
          nlinarith [mul_pos (by linarith : (0 : ℝ) < x - 2) (by linarith : (0 : ℝ) < x - 5)]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have n1 : x ≠ 1 := by intro h; linarith
      have n2 : x ≠ 5 / 3 := by intro h; linarith
      refine ⟨n1, n2, ?_⟩
      suffices hs : x / (3 * x - 5) - 2 / (x - 1) ≤ 0 by linarith
      have e := hN x n1 n2
      generalize x / (3 * x - 5) - 2 / (x - 1) = q at e ⊢
      by_contra hc
      push_neg at hc
      nlinarith [mul_pos hc (mul_pos (by linarith : (0 : ℝ) < x - 1) (by linarith : (0 : ℝ) < 5 - 3 * x)), mul_pos (by linarith : (0 : ℝ) < 2 - x) (by linarith : (0 : ℝ) < 5 - x)]
    · have n1 : x ≠ 1 := by intro h; linarith
      have n2 : x ≠ 5 / 3 := by intro h; linarith
      refine ⟨n1, n2, ?_⟩
      suffices hs : x / (3 * x - 5) - 2 / (x - 1) ≤ 0 by linarith
      have e := hN x n1 n2
      generalize x / (3 * x - 5) - 2 / (x - 1) = q at e ⊢
      by_contra hc
      push_neg at hc
      nlinarith [mul_pos hc (mul_pos (by linarith : (0 : ℝ) < 3 * x - 5) (by linarith : (0 : ℝ) < x - 1)), mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ 5 - x)]
