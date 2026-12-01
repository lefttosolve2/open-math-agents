import OMAStatements.S_mo_499217

open Matrix OMA.S_mo_499217
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_499217.main := by
  intro n A B hFeasible hOptimal
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hDiff, hB, hTrace⟩ := hFeasible
  by_contra hNe
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : B⁻¹.trace < d := lt_of_le_of_ne hTrace hNe
  let c : ℝ := max (1 / 2) ((B⁻¹.trace / d + 1) / 2)
  have hc : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hc1 : c < 1 := max_lt (by norm_num) (by linarith [(div_lt_one hd).2 ht])
  have htc : B⁻¹.trace ≤ c * d := (div_le_iff₀ hd).mp <|
    (show B⁻¹.trace / d ≤ (B⁻¹.trace / d + 1) / 2 by
      linarith [(div_lt_one hd).2 ht]).trans (le_max_right _ _)
  have hInv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    simpa [Units.smul_def] using Matrix.inv_smul' B (Units.mk0 c hc.ne')
      (((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit))
  have hScaled : Feasible (c • A) (c • B) := by
    refine ⟨⟨c • a, ?_⟩, ⟨c • b, ?_⟩, ?_, hB.smul hc, ?_⟩
    · intro i j
      by_cases hij : i ≤ j <;> simp [Matrix.smul_apply, ha, hij]
    · intro i j
      simp [Matrix.smul_apply, hb]
    · rw [← smul_sub]
      exact hDiff.smul hc.le
    · change (c • B)⁻¹.trace ≤ d
      rw [hInv, Matrix.trace_smul, smul_eq_mul, ← div_eq_inv_mul]
      exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using htc)
  have hA : A.PosDef := by
    simpa using hB.posSemidef_add hDiff
  let ones : Fin (n + 1) → ℝ := fun _ => 1
  have hOnes : ones ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin (n + 1))
    norm_num [ones] at he
  have hPos : 0 < objective A := by
    apply div_pos _ hd
    simpa [ones, dotProduct, Matrix.mulVec] using hA.dotProduct_mulVec_pos hOnes
  have hObj : objective (c • A) = c * objective A := by
    unfold objective
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  have hLower := hOptimal (c • A) (c • B) hScaled
  rw [hObj] at hLower
  exact (not_le_of_gt (mul_lt_of_lt_one_left hPos hc1)) hLower
