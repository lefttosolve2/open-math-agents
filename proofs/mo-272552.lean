import OMAStatements.S_mo_272552

/-! Explicit certificate for Vikram’s MO272552. Formalization by AndrewG179. -/
noncomputable section
namespace MO272552
open OMA.S_mo_272552

def M : Mat 3 := !![2,2,7; 2,5,14; 7,14,50]
def U : Mat 3 := !![6/10,3/10,1/10; 3/10,5/10,2/10; 1/10,2/10,7/10]
def V : Mat 3 := !![8/10,2/10,0; 2/10,6/10,2/10; 0,2/10,8/10]
def x : Fin 3 → ℝ := ![1,0,0]
def W : Mat 3 := (1/2 : ℝ) • U + (1/2 : ℝ) • V

@[local simp] private theorem vec3last {α : Type*} (a : α) (v : Fin 2 → α) :
    Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl

-- Quadratic-form certificates for the three positive definite matrices.
private theorem coordSqPos {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  by_contra! h
  apply hw
  funext i
  change w i = 0
  have h0 : w 0 ^ 2 = 0 := by linarith only [h, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h1 : w 1 ^ 2 = 0 := by linarith only [h, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h2 : w 2 ^ 2 = 0 := by linarith only [h, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  fin_cases i
  · exact sq_eq_zero_iff.mp h0
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp h2

theorem pds : M.PosDef ∧ U.PosDef ∧ V.PosDef := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.conjTranspose_apply]
    · intro w hw
      have h := coordSqPos hw
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        nlinarith only [h, sq_nonneg (w 0 + 2*w 1 + 7*w 2)]
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.conjTranspose_apply]
    · intro w hw
      have h := coordSqPos hw
      simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        nlinarith only [h, sq_nonneg (w 0), sq_nonneg (w 2),
          sq_nonneg (w 0 + w 1), sq_nonneg (2*w 0 + w 1),
          sq_nonneg (w 0 + w 2), sq_nonneg (w 1 + w 2)]
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, Matrix.conjTranspose_apply]
    · intro w hw
      have h := coordSqPos hw
      simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        nlinarith only [h, sq_nonneg (w 0), sq_nonneg (w 2),
          sq_nonneg (w 0 + w 1), sq_nonneg (w 1 + w 2)]

/- Fragment after prefix, inside MO272552, open OMA.S_mo_272552. -/
theorem notW (b : Bool) : W ∉ feasible M x b := by
  intro hw
  obtain ⟨_, _, _, _, y, hy, hey⟩ := hw
  have e0 := congrFun hey (0 : Fin 3)
  have e1 := congrFun hey (1 : Fin 3)
  have e2 := congrFun hey (2 : Fin 3)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, W, U, V, M, x,
    Matrix.add_apply, Matrix.smul_apply] at e0 e1 e2
  linarith only [e0, e1, e2, hy (1 : Fin 3)]

private theorem memU (b : Bool) : U ∈ feasible M x b := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp pds.2.1.isUnit, fun _ => pds.2.1,
    ![1,0,19], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [U]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_three, U]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, U, M, x]

private theorem memV (b : Bool) : V ∈ feasible M x b := by
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp pds.2.2.isUnit, fun _ => pds.2.2,
    ![5/2,0,21/2], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [V]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_three, V]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, V, M, x]

end MO272552
open MO272552 OMA.S_mo_272552 in
theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, M, x, ?_, pds.1, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  · intro i; fin_cases i <;> norm_num [x]
  · rw [Fin.sum_univ_three]; change (1:ℝ) + 0 + 0 = 1; norm_num
  · intro b E _ _ C f hc he
    have hcv := hc.affine_image f
    rw [he] at hcv
    apply notW b
    exact hcv (memU b) (memV b) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)

end
