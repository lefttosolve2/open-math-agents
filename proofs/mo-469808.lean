import OMAStatements.S_mo_469808

-- Problem: Machin-like formulas for π/4 (MathOverflow 469808)
-- Upstream: formal-conjectures statements/mo-469808.lean (declaration OMA.S_mo_469808.main)
-- Credit: @yhay81
-- Repeated use of arctan x + arctan y = arctan ((x + y) / (1 - x y)) for x y < 1, ending in
-- arctan 1 = π / 4; Machin's formula is in Mathlib.

namespace OMA.P469808

open Real

theorem add2 (x y : ℝ) (h : x * y < 1) : arctan x + arctan y = arctan ((x + y) / (1 - x * y)) :=
  arctan_add h

end OMA.P469808

open Real OMA.P469808 in
theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := four_mul_arctan_inv_5_sub_arctan_inv_239
    simpa [one_div] using this
  · rw [add2 _ _ (by norm_num)]
    norm_num [arctan_one]
  · have h1 : 2 * arctan (1 / 2 : ℝ) = arctan (4 / 3) := by
      rw [two_mul, add2 _ _ (by norm_num)]
      norm_num
    rw [h1, sub_eq_add_neg, ← arctan_neg, add2 _ _ (by norm_num)]
    norm_num [arctan_one]
  · have h1 : 2 * arctan (1 / 3 : ℝ) = arctan (3 / 4) := by
      rw [two_mul, add2 _ _ (by norm_num)]
      norm_num
    rw [h1, add2 _ _ (by norm_num)]
    norm_num [arctan_one]
  · rw [add2 (1 / 2) (1 / 5) (by norm_num), add2 _ _ (by norm_num)]
    norm_num [arctan_one]
