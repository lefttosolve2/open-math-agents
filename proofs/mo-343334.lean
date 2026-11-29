import OMAStatements.S_mo_343334
import Mathlib

namespace OMA.P343334

open OMA.S_mo_343334

theorem main : ∀ p q c : ℝ, p = 2 → q = 2 → 1 / p + 1 / q = 1 → 0 < c →
    (2 : ℝ) ^ (1 / c) = p ^ (1 / p) * q ^ (1 / q) →
    ∀ x : ℝ, 0 ≤ x → x < 1 →
      (1 - x ^ p) ^ (1 / p) * (1 - x ^ q) ^ (1 / q) = (1 - x) * (1 + x ^ c) ^ (1 / c) := by
  intro p q c hp hq _ hc h x hx0 hx1
  subst hp hq
  have h2 : (2 : ℝ) ^ (1 / (2 : ℝ)) * (2 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [h2] at h
  have hc1 : c = 1 := by
    have h3 : (2 : ℝ) ^ (1 / c) = (2 : ℝ) ^ (1 : ℝ) := by rw [h]; simp
    have h4 : 1 / c = 1 := le_antisymm
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp h3.le)
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp h3.ge)
    have : c = 1 := by field_simp at h4; linarith
    exact this
  subst hc1
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
  have hpos : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [hx2, ← Real.rpow_add' hpos (by norm_num)]
  norm_num
  ring

end OMA.P343334

theorem OMA.solution : type_of% @OMA.S_mo_343334.main := OMA.P343334.main
