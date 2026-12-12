import OMAStatements.S_mo_343334
import Mathlib

/-!
# MO 343334, case `p = q = 2`

`2^(1/c) = 2^(1/2) · 2^(1/2) = 2` forces `1/c = 1` (take logarithms), so `c = 1`. Then both sides
equal `1 - x²`: the left side is `(1 - x²)^(1/2 + 1/2)` since `1 - x² > 0`, and the right side is
`(1 - x)(1 + x)`.
-/

namespace OMA.P343334

theorem main' : ∀ p q c : ℝ, p = 2 → q = 2 → 1 / p + 1 / q = 1 → 0 < c →
    (2 : ℝ) ^ (1 / c) = p ^ (1 / p) * q ^ (1 / q) →
    ∀ x : ℝ, 0 ≤ x → x < 1 →
      (1 - x ^ p) ^ (1 / p) * (1 - x ^ q) ^ (1 / q) = (1 - x) * (1 + x ^ c) ^ (1 / c) := by
  intro p q c hp hq _ hc h x hx0 hx1
  subst hp hq
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [h2] at h
  have hl : (1 / c) * Real.log 2 = 1 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num), h, one_mul]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hc1 : 1 / c = 1 := mul_right_cancel₀ hlog hl
  have hc' : c = 1 := by
    rw [div_eq_one_iff_eq hc.ne'] at hc1; exact hc1.symm
  subst hc'
  rw [Real.rpow_two]
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  rw [← Real.rpow_add hpos]
  norm_num
  ring

end OMA.P343334

theorem OMA.solution : type_of% @OMA.S_mo_343334.main := OMA.P343334.main'
