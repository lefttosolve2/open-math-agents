import OMAStatements.S_mo_392481
import Mathlib

/-!
# Proof of MO 392481: Minimum solution size for 2X + 1 ≡ 0 (mod p)

For an odd prime `p`, `x = (p - 1) / 2` witnesses `max 1 |x| = (p - 1) / 2`, while any
nonzero multiple `2 * x + 1 = p * q` satisfies `p ≤ p * |q| = |2 * x + 1| ≤ 2 * |x| + 1`,
forcing `(p - 1) / 2 ≤ |x| ≤ max 1 |x|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  have hp3 : (3 : ℤ) ≤ p := by
    have : 2 ≤ p := hp.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hp_odd : (p : ℤ) % 2 = 1 := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    omega
  constructor
  · refine ⟨((p : ℤ) - 1) / 2, ?_, ?_, ?_⟩
    · omega
    · exact ⟨1, by omega⟩
    · rcases le_total 0 (((p : ℤ) - 1) / 2) with h | h <;> rw [abs_of_nonneg (by omega)] <;> omega
  · rintro m ⟨x, hx0, ⟨q, hq⟩, rfl⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
      exact hx0 hq
    have hq_abs : 1 ≤ |q| := by
      rcases lt_or_gt_of_ne hq0 with hn | hp'
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp']; omega
    have hmul : (p : ℤ) ≤ (p : ℤ) * |q| := by nlinarith
    have habs_eq : |2 * x + 1| = (p : ℤ) * |q| := by
      rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ p)]
    have habs_le : |2 * x + 1| ≤ 2 * |x| + 1 := by
      rcases le_total 0 x with h | h <;> rcases le_total 0 (2 * x + 1) with h2 | h2
      · rw [abs_of_nonneg h, abs_of_nonneg h2]
      · rw [abs_of_nonneg h, abs_of_nonpos h2]; omega
      · rw [abs_of_nonpos h, abs_of_nonneg h2]; omega
      · rw [abs_of_nonpos h, abs_of_nonpos h2]; omega
    have hx_ge : ((p : ℤ) - 1) / 2 ≤ |x| := by omega
    exact le_trans hx_ge (le_max_right 1 |x|)
