import OMAStatements.S_arxiv_2308_11832
import Mathlib

/-!
With `a = Q / 2` and `b = sqrt (4 - Q ^ 2) / 2` one has `a * a + b * b = 1`, because
`4 - Q ^ 2` is nonnegative. Both identities then hold in any real vector space: expanding the
scalar multiplications leaves `(a * a + b * b) • x`, the mixed terms cancelling.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q hQ0 hQ2 Φ₂ Ψ
  have key : ∀ (a b : ℝ), a * a + b * b = 1 → ∀ x y : V,
      a • (a • x + b • y) + b • (b • x - a • y) = x ∧
      b • (a • x + b • y) - a • (b • x - a • y) = y := by
    intro a b hab x y
    constructor
    · have h1 : a • (a • x + b • y) + b • (b • x - a • y) = (a * a + b * b) • x := by
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, add_smul,
          mul_comm b a]
        abel
      rw [h1, hab, one_smul]
    · have h2 : b • (a • x + b • y) - a • (b • x - a • y) = (a * a + b * b) • y := by
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, add_smul,
          mul_comm b a]
        abel
      rw [h2, hab, one_smul]
  have hs : Real.sqrt (4 - Q ^ 2) ^ 2 = 4 - Q ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_pos hQ0 (sub_pos.mpr hQ2)])
  have hab : (Q / 2) * (Q / 2) +
      (Real.sqrt (4 - Q ^ 2) / 2) * (Real.sqrt (4 - Q ^ 2) / 2) = 1 := by
    linear_combination (1 / 4 : ℝ) * hs
  exact key (Q / 2) (Real.sqrt (4 - Q ^ 2) / 2) hab Φ₂ Ψ
