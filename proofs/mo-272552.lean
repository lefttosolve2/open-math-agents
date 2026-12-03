import OMAStatements.S_mo_272552

-- Credit: @Oceanswave

/-!
We exhibit a `3 × 3` entrywise-positive symmetric positive definite matrix `M` and probability
vector `x = (1, 0, 0)` such that `feasible M x spd` is nonconvex for both `spd = true` and
`spd = false`, hence cannot be the image of any convex set under an affine map.

Explicitly, with
`M = !![30, 5, 2; 5, 10, 5; 2, 5, 200]`,
`L₁ = !![1/2, 3/10, 1/5; 3/10, 7/10, 0; 1/5, 0, 4/5]`, and
`L₂ = !![1, 0, 0; 0, 4/5, 1/5; 0, 1/5, 4/5]`,
both `L₁` and `L₂` are entrywise nonnegative, column-stochastic, invertible, and symmetric positive
definite, with nonnegative witnesses `y₁ = ![977/90, 139/30, 4537/90]` and `y₂ = ![30, 6, 1]`
satisfying `Lᵢ yᵢ = M Lᵢ x`. However, their midpoint `Lₘ = (1/2) • L₁ + (1/2) • L₂` forces
`42 * y 1 = -261 / 5 < 0` for any solution `y` of `Lₘ y = M Lₘ x`, contradicting `0 ≤ y 1`.
-/

private def M0 : OMA.S_mo_272552.Mat 3 :=
  !![30, 5, 2; 5, 10, 5; 2, 5, 200]

private def x0 : Fin 3 → ℝ := ![1, 0, 0]

private noncomputable def L1 : OMA.S_mo_272552.Mat 3 :=
  !![1 / 2, 3 / 10, 1 / 5; 3 / 10, 7 / 10, 0; 1 / 5, 0, 4 / 5]

private noncomputable def L2 : OMA.S_mo_272552.Mat 3 :=
  !![1, 0, 0; 0, 4 / 5, 1 / 5; 0, 1 / 5, 4 / 5]

private noncomputable def y1 : Fin 3 → ℝ := ![977 / 90, 139 / 30, 4537 / 90]

private def y2 : Fin 3 → ℝ := ![30, 6, 1]

private lemma M0_posDef : M0.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M0, Matrix.conjTranspose_apply]
  · intro v hv
    have hq : dotProduct (star v) (M0.mulVec v) =
        23 * (v 0) ^ 2 + 5 * (v 0 + v 1) ^ 2 + 2 * (v 0 + v 2) ^ 2 +
          5 * (v 1 + v 2) ^ 2 + 193 * (v 2) ^ 2 := by
      simp only [M0, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    by_cases h0 : v 0 = 0
    · rw [h0]
      by_cases h1 : v 1 = 0
      · rw [h1]
        by_cases h2 : v 2 = 0
        · exact False.elim (hv (by ext i; fin_cases i; exact h0; exact h1; exact h2))
        · nlinarith [sq_pos_of_ne_zero h2]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2),
        sq_nonneg (v 1 + v 2), sq_nonneg (v 2)]

private lemma L1_posDef : L1.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L1, Matrix.conjTranspose_apply]
  · intro v hv
    have hq : dotProduct (star v) (L1.mulVec v) =
        (3 / 10) * (v 0 + v 1) ^ 2 + (1 / 5) * (v 0 + v 2) ^ 2 +
          (2 / 5) * (v 1) ^ 2 + (3 / 5) * (v 2) ^ 2 := by
      simp only [L1, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    by_cases h1 : v 1 = 0
    · rw [h1]
      by_cases h2 : v 2 = 0
      · rw [h2]
        by_cases h0 : v 0 = 0
        · exact False.elim (hv (by ext i; fin_cases i; exact h0; exact h1; exact h2))
        · nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0), sq_nonneg (v 0 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2),
        sq_nonneg (v 2)]

private lemma L2_posDef : L2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L2, Matrix.conjTranspose_apply]
  · intro v hv
    have hq : dotProduct (star v) (L2.mulVec v) =
        (v 0) ^ 2 + (3 / 5) * (v 1) ^ 2 + (3 / 5) * (v 2) ^ 2 +
          (1 / 5) * (v 1 + v 2) ^ 2 := by
      simp only [L2, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    by_cases h0 : v 0 = 0
    · rw [h0]
      by_cases h1 : v 1 = 0
      · rw [h1]
        by_cases h2 : v 2 = 0
        · exact False.elim (hv (by ext i; fin_cases i; exact h0; exact h1; exact h2))
        · nlinarith [sq_pos_of_ne_zero h2]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 1 + v 2)]

private lemma L1_mem_feasible (spd : Bool) : L1 ∈ OMA.S_mo_272552.feasible M0 x0 spd := by
  refine ⟨?_, ?_, ?_, fun _ => L1_posDef, y1, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [L1, Matrix.of_apply]; norm_num)
  · intro j
    fin_cases j <;>
      (simp only [L1, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num)
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp only [L1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · intro i
    fin_cases i <;>
      (simp only [y1]; norm_num)
  · ext i
    fin_cases i <;>
      (simp only [L1, M0, x0, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]; norm_num)

private lemma L2_mem_feasible (spd : Bool) : L2 ∈ OMA.S_mo_272552.feasible M0 x0 spd := by
  refine ⟨?_, ?_, ?_, fun _ => L2_posDef, y2, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [L2, Matrix.of_apply]; norm_num)
  · intro j
    fin_cases j <;>
      (simp only [L2, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num)
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp only [L2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · intro i
    fin_cases i <;>
      (simp only [y2]; norm_num)
  · ext i
    fin_cases i <;>
      (simp only [L2, M0, x0, y2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]; norm_num)

private lemma midpoint_not_mem_feasible (spd : Bool) :
    ((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2) ∉ OMA.S_mo_272552.feasible M0 x0 spd := by
  rintro ⟨_, _, _, _, y, hy_nonneg, hy_eq⟩
  have h0 := congr_fun hy_eq 0
  have h1 := congr_fun hy_eq 1
  have h2 := congr_fun hy_eq 2
  simp only [L1, L2, M0, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  linarith [hy_nonneg 1]

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, M0, x0, ?_, M0_posDef, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [M0, Matrix.of_apply]; norm_num)
  · intro i
    fin_cases i <;>
      (simp only [x0]; norm_num)
  · simp [x0, Fin.sum_univ_three]
  · intro spd E _ _ C f hC hfeq
    have hconv : Convex ℝ (OMA.S_mo_272552.feasible M0 x0 spd) := by
      rw [← hfeq]
      exact hC.affine_image f
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    exact midpoint_not_mem_feasible spd
      (hconv (L1_mem_feasible spd) (L2_mem_feasible spd) hhalf hhalf hsum)
