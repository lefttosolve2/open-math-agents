import OMAStatements.S_mo_353129

open OMA.S_mo_353129 Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_353129.main := by
  intro n X U V d h
  dsimp only
  have hy : (of fun i j => X i j ^ 2) = leftFactor U d * rightFactor V := by
    ext i j
    rw [h, of_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [leftFactor, rightFactor, Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k' _
    ring
  change (∀ (l : ℝ) x, (of fun i j => X i j ^ 2) *ᵥ x = _ ↔ _) ∧
    (∀ (l : ℝ), l ≠ 0 → ∀ x, (x ≠ 0 ∧ (of fun i j => X i j ^ 2) *ᵥ x = _) ↔ _)
  rw [hy]
  simp only [← Matrix.mulVec_mulVec]
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro l hl x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨rightFactor V *ᵥ x, ?_, ?_, ?_⟩
    · intro hz
      apply hx
      rw [hz, Matrix.mulVec_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left hl
    · rw [h, Matrix.mulVec_smul]
    · rw [h, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rintro ⟨z, hz, hzl, rfl⟩
    have hB : rightFactor V *ᵥ (l⁻¹ • (leftFactor U d *ᵥ z)) = z := by
      rw [Matrix.mulVec_smul, hzl, smul_smul, inv_mul_cancel₀ hl, one_smul]
    constructor
    · intro h
      rw [h, Matrix.mulVec_zero] at hB
      exact hz hB.symm
    · rw [hB, smul_smul, mul_inv_cancel₀ hl, one_smul]
