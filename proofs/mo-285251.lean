import OMAStatements.S_mo_285251
import Mathlib

-- Problem: mo-285251
-- Upstream: https://mathoverflow.net/questions/285251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285251

open S_mo_285251

theorem coordDerivs (x0 a b t w : ℝ) :
    HasDerivAt (fun z => gbmCoord x0 a b t z) (b * gbmCoord x0 a b t w) w ∧
    HasDerivAt (fun z => b * gbmCoord x0 a b t z) (b ^ 2 * gbmCoord x0 a b t w) w ∧
    HasDerivAt (fun z => gbmCoord x0 a b z w) ((a - b ^ 2 / 2) * gbmCoord x0 a b t w) t ∧
    (a - b ^ 2 / 2) * gbmCoord x0 a b t w + (1 / 2 : ℝ) * (b ^ 2 * gbmCoord x0 a b t w) =
      a * gbmCoord x0 a b t w := by
  have hw : HasDerivAt (fun z => gbmCoord x0 a b t z) (b * gbmCoord x0 a b t w) w := by
    have h := ((((hasDerivAt_const_mul b (x := w)).const_add
      ((a - b ^ 2 / 2) * t)).exp).const_mul x0)
    convert h using 1 <;> first | rfl | (unfold gbmCoord; ring)
  refine ⟨hw, ?_, ?_, by ring⟩
  · simpa only [pow_two, mul_assoc] using hw.const_mul b
  · have h := (((hasDerivAt_const_mul (a - b ^ 2 / 2) (x := t)).add_const (b * w)).exp).const_mul x0
    convert h using 1 <;> first | rfl | (unfold gbmCoord; ring)

theorem scaledUnit {N : ℕ} (r s : Fin N) (c : ℝ) :
    c • elemMat r s = Matrix.single r s c := by
  ext i j
  simp only [Matrix.smul_apply, elemMat, Matrix.single_apply, smul_eq_mul]
  by_cases h : i = r ∧ j = s
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬ (r = i ∧ s = j) := fun ⟨hr, hs⟩ => h ⟨hr.symm, hs.symm⟩
    simp [h, h']

theorem matrixVariation (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    (∑ r : Fin N, ∑ s : Fin N, (B r s • elemMat r s) * (B r s • elemMat r s)) =
      Matrix.diagonal (fun i : Fin N => (B i i) ^ 2) := by
  have row (r : Fin N) :
      (∑ s : Fin N, (B r s • elemMat r s) * (B r s • elemMat r s)) =
        Matrix.single r r ((B r r) ^ 2) := by
    rw [Finset.sum_eq_single r]
    · simp [scaledUnit, pow_two]
    · intro s _ h
      rw [scaledUnit]
      exact Matrix.single_mul_single_of_ne (B r s) r s r h (B r s)
    · simp
  simp only [row]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · have hz (r : Fin N) : ¬ (r = i ∧ r = j) := fun ⟨hi, hj⟩ => h (hi.symm.trans hj)
    simp [hz, h]

theorem triangularExp (u v w : ℝ) (hne : u ≠ v) :
    expUT2 u v w 0 = 1 ∧
    ∀ (t : ℝ) (i j : Fin 2),
      HasDerivAt (fun z => expUT2 u v w z i j) ((matUT2 u v w * expUT2 u v w t) i j) t := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [expUT2, Matrix.one_apply]
  · intro t i j
    have hu := (hasDerivAt_mul_const u (x := t)).exp
    have hv := (hasDerivAt_mul_const v (x := t)).exp
    fin_cases i <;> fin_cases j
    · simpa [expUT2, matUT2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hu
    · have h := ((hu.sub hv).const_mul w).div_const (u - v)
      simp [expUT2, matUT2, Matrix.mul_apply, Fin.sum_univ_two]
      convert h using 1 <;> first | rfl | (field_simp [sub_ne_zero.mpr hne]; ring)
    · simpa [expUT2, matUT2, Matrix.mul_apply, Fin.sum_univ_two] using (hasDerivAt_const t (0 : ℝ))
    · simpa [expUT2, matUT2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hv

theorem expObstruction (w : ℝ) (hw : w ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun u => expUT2 u 0 w 1 0 1) d 1 ∧
      d ≠ (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 := by
  refine ⟨w, ?_, ?_⟩
  · have h := (((Real.hasDerivAt_exp (1 : ℝ)).sub_const 1).const_mul w).div
      (hasDerivAt_id' (1 : ℝ)) one_ne_zero
    simp [expUT2]
    convert h using 1 <;> first | rfl | (simp; ring)
  · simp [elemMat, expUT2, Matrix.mul_apply, Fin.sum_univ_two]
    intro heq
    have hexp : 1 + 1 < Real.exp (1 : ℝ) := Real.add_one_lt_exp one_ne_zero
    have hzero : w * (Real.exp 1 - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h | h
    · exact hw h
    · linarith

theorem upperComm (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsUpperTri2 A) (hB : IsUpperTri2 B) :
    matComm A B = matUT2 0 0 (matComm A B 0 1) := by
  unfold IsUpperTri2 at hA hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm, matUT2, Matrix.mul_apply, Fin.sum_univ_two, hA, hB] <;> ring

theorem upperDerived (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsUpperTri2 A) (hB : IsUpperTri2 B) (hC : IsUpperTri2 C) (hD : IsUpperTri2 D) :
    matComm (matComm A B) (matComm C D) = 0 := by
  conv_lhs =>
    arg 1
    rw [upperComm A B hA hB]
  conv_lhs =>
    arg 2
    rw [upperComm C D hC hD]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matComm, matUT2, Matrix.mul_apply, Fin.sum_univ_two]

theorem tracelessDerived (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsTraceless2 A) :
    ∃ (X1 Y1 X2 Y2 X3 Y3 : Matrix (Fin 2) (Fin 2) ℝ),
      IsTraceless2 X1 ∧ IsTraceless2 Y1 ∧
      IsTraceless2 X2 ∧ IsTraceless2 Y2 ∧
      IsTraceless2 X3 ∧ IsTraceless2 Y3 ∧
      A = matComm X1 Y1 + matComm X2 Y2 + matComm X3 Y3 := by
  unfold IsTraceless2 at hA
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  refine ⟨H, !![0, A 0 1 / 2; 0, 0], H, !![0, 0; -(A 1 0) / 2, 0],
    !![0, 1; 0, 0], !![0, 0; A 0 0, 0], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [IsTraceless2, H]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, matComm, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

end OMA.Aux_mo_285251

theorem OMA.solution : type_of% @OMA.S_mo_285251.main := by
  exact ⟨OMA.Aux_mo_285251.coordDerivs, OMA.Aux_mo_285251.matrixVariation,
    OMA.Aux_mo_285251.triangularExp, OMA.Aux_mo_285251.expObstruction,
    OMA.Aux_mo_285251.upperDerived, OMA.Aux_mo_285251.tracelessDerived⟩
