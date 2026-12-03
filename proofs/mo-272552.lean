import OMAStatements.S_mo_272552
namespace OMA.X_mo_272552

open OMA.S_mo_272552 Matrix

private def symmetricThree (a b c d e f : ℝ) : Mat 3 :=
  !![a, d, e; d, b, f; e, f, c]

private theorem posDef_of_margins {a b c d e f : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : d + e < a) (hb : d + f < b) (hc : e + f < c) :
    (symmetricThree a b c d e f).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [symmetricThree, conjTranspose_apply]
  · intro u hu
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra! h
      apply hu
      funext i
      fin_cases i
      exacts [h.1, h.2.1, h.2.2]
    have heq :
        star u ⬝ᵥ (symmetricThree a b c d e f).mulVec u =
          (a - d - e) * (u 0)^2 + (b - d - f) * (u 1)^2 + (c - e - f) * (u 2)^2 +
            d * (u 0 + u 1)^2 + e * (u 0 + u 2)^2 + f * (u 1 + u 2)^2 := by
      simp [symmetricThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_two]
      ring
    rw [heq]
    have ha' : 0 < a - d - e := by linarith
    have hb' : 0 < b - d - f := by linarith
    have hc' : 0 < c - e - f := by linarith
    have h0 := mul_nonneg ha'.le (sq_nonneg (u 0))
    have h1 := mul_nonneg hb'.le (sq_nonneg (u 1))
    have h2 := mul_nonneg hc'.le (sq_nonneg (u 2))
    have hd' := mul_nonneg hd (sq_nonneg (u 0 + u 1))
    have he' := mul_nonneg he (sq_nonneg (u 0 + u 2))
    have hf' := mul_nonneg hf (sq_nonneg (u 1 + u 2))
    rcases hne with h | h | h
    · linarith [mul_pos ha' (sq_pos_of_ne_zero h)]
    · linarith [mul_pos hb' (sq_pos_of_ne_zero h)]
    · linarith [mul_pos hc' (sq_pos_of_ne_zero h)]

private noncomputable def M : Mat 3 := symmetricThree 4 3 11 1 1 1
private noncomputable def x : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def L : Mat 3 :=
  symmetricThree (4/7) (5/7) (4/7) (1/7) (2/7) (1/7)
private noncomputable def R : Mat 3 :=
  symmetricThree (6/7) (5/7) (4/7) 0 (1/7) (2/7)

private theorem leftFeasible (s : Bool) : L ∈ feasible M x s := by
  have hp : L.PosDef := by apply posDef_of_margins <;> norm_num
  refine ⟨?_, ?_, ?_, fun _ => hp, ![25/14, 2/7, 81/14], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L, symmetricThree]
  · intro j
    fin_cases j <;> norm_num [L, symmetricThree, Fin.sum_univ_three, Matrix.cons_val_two]
  · exact (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [L, M, x, symmetricThree, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem rightFeasible (s : Bool) : R ∈ feasible M x s := by
  have hp : R.PosDef := by apply posDef_of_margins <;> norm_num
  refine ⟨?_, ?_, ?_, fun _ => hp, ![47/13, 1/13, 43/13], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [R, symmetricThree]
  · intro j
    fin_cases j <;> norm_num [R, symmetricThree, Fin.sum_univ_three, Matrix.cons_val_two]
  · exact (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [R, M, x, symmetricThree, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem midpointInfeasible (s : Bool) : midpoint ℝ L R ∉ feasible M x s := by
  rintro ⟨_, _, _, _, y, hy, h⟩
  have hmid : midpoint ℝ L R =
      symmetricThree (10/14) (10/14) (8/14) (1/14) (3/14) (3/14) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [midpoint, L, R, symmetricThree, invOf_eq_inv, AffineMap.lineMap_apply_module, Matrix.smul_apply]
  rw [hmid] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  norm_num [M, x, symmetricThree, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2
  have hneg : y 1 = -(4/315) := by
    linear_combination (1/45) * h0 + (71/45) * h1 - (27/45) * h2
  linarith [hy 1]

end OMA.X_mo_272552

open OMA.S_mo_272552 OMA.X_mo_272552

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, M, x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M, symmetricThree]
  · apply posDef_of_margins <;> norm_num
  · intro i
    fin_cases i <;> norm_num [x]
  · norm_num [x, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro s E _ _ C f hC he
    have hc := hC.affine_image f
    rw [he] at hc
    exact midpointInfeasible s (hc.midpoint_mem (leftFeasible s) (rightFeasible s))
