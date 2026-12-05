import OMAStatements.S_mo_185349
import Mathlib
open OMA.S_mo_185349
namespace OMAAux_S_mo_185349

theorem main_aux : ¬ (∃ c : ℝ, 0 < c ∧ ∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop ∧
      ∀ x y z : ℤ, x ^ 4 + y ^ 4 - z ^ 4 ≠ 0 →
        c * g (H x y z) ≤ |((x ^ 4 + y ^ 4 - z ^ 4 : ℤ) : ℝ)|) := by
  rintro ⟨c, hc, g, hg, h⟩
  have h2 := (hg.eventually_gt_atTop (1 / c)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := h2.exists
  have h3 := h 1 n n (by
    have : (1:ℤ) ^ 4 + (n:ℤ) ^ 4 - (n:ℤ) ^ 4 = 1 := by ring
    rw [this]; exact one_ne_zero)
  have h4 : (1:ℤ) ^ 4 + (n:ℤ) ^ 4 - (n:ℤ) ^ 4 = 1 := by ring
  have h5 : H 1 n n = n := by
    unfold H
    rw [Int.natAbs_one, Int.natAbs_natCast, max_self, max_eq_right hn1]
  rw [h4, h5, Int.cast_one, abs_one] at h3
  rw [div_lt_iff₀ hc] at hn
  linarith [mul_comm c (g n)]
end OMAAux_S_mo_185349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by exact @OMAAux_S_mo_185349.main_aux
