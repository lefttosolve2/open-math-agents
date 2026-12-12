import OMAStatements.S_mo_285251
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open OMA.S_mo_285251

namespace OMA.P_mo_285251

theorem scaledElem {N : ℕ} (c : ℝ) (r s : Fin N) :
    c • elemMat r s = Matrix.single r s c := by
  ext i j
  rw [Matrix.smul_apply, Matrix.single_apply]
  unfold elemMat
  by_cases h : i = r ∧ j = s
  · rcases h with ⟨rfl, rfl⟩
    simp [smul_eq_mul]
  · have h' : ¬ (r = i ∧ s = j) := by
      intro ⟨hr, hs⟩
      exact h ⟨hr.symm, hs.symm⟩
    simp [h, h', smul_eq_mul]

theorem quadratic (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    (∑ r : Fin N, ∑ s : Fin N, (B r s • elemMat r s) * (B r s • elemMat r s)) =
      Matrix.diagonal (fun i : Fin N => (B i i) ^ 2) := by
  classical
  simp only [scaledElem]
  have h (r s : Fin N) :
      Matrix.single r s (B r s) * Matrix.single r s (B r s) =
        if s = r then Matrix.single r r ((B r r) ^ 2) else 0 := by
    by_cases e : s = r
    · subst s
      simp [pow_two]
    · simp [e]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
  · have hn (r : Fin N) : ¬ (r = i ∧ r = j) := by
      intro ⟨hi, hj⟩
      exact e (hi.symm.trans hj)
    simp [e, hn]

theorem coord (x a b t w : ℝ) :
    HasDerivAt (fun z => gbmCoord x a b t z) (b * gbmCoord x a b t w) w ∧
    HasDerivAt (fun z => b * gbmCoord x a b t z) (b ^ 2 * gbmCoord x a b t w) w ∧
    HasDerivAt (fun z => gbmCoord x a b z w) ((a - b ^ 2 / 2) * gbmCoord x a b t w) t := by
  have hw : HasDerivAt (fun z : ℝ => b * z) b w := hasDerivAt_const_mul b
  have ht : HasDerivAt (fun z : ℝ => (a - b ^ 2 / 2) * z) (a - b ^ 2 / 2) t :=
    hasDerivAt_const_mul _
  have hw' : HasDerivAt (fun z => gbmCoord x a b t z) (b * gbmCoord x a b t w) w := by
    convert ((hw.const_add ((a - b ^ 2 / 2) * t)).exp.const_mul x) using 1 <;>
      first | rfl | (simp only [gbmCoord]; ring)
  refine ⟨hw', ?_, ?_⟩
  · convert hw'.const_mul b using 1 <;> first | rfl | ring
  · convert ((ht.add_const (b * w)).exp.const_mul x) using 1 <;>
      first | rfl | (simp only [gbmCoord]; ring)

theorem expTime (u t : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (z * u)) (Real.exp (t * u) * u) t := by
  have h : HasDerivAt (fun z : ℝ => z * u) (1 * u) t := (hasDerivAt_id' t).mul_const u
  simpa using h.exp

theorem upperExp (u v w : ℝ) (hne : u ≠ v) :
    expUT2 u v w 0 = 1 ∧ ∀ (t : ℝ) (i j : Fin 2),
      HasDerivAt (fun z => expUT2 u v w z i j)
        ((matUT2 u v w * expUT2 u v w t) i j) t := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [expUT2, Matrix.one_apply]
  · intro t i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matUT2, expUT2, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [mul_comm] using expTime u t
    · convert (((expTime u t).sub (expTime v t)).const_mul w).div_const (u - v) using 1 <;>
        first | rfl | (field_simp [sub_ne_zero.mpr hne] <;> ring)
    · exact hasDerivAt_const t 0
    · simpa [mul_comm] using expTime v t

theorem obstruction (w : ℝ) (hw : w ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun u => expUT2 u 0 w 1 0 1) d 1 ∧
      d ≠ (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 := by
  refine ⟨w, ?_, ?_⟩
  · have h : HasDerivAt (fun z : ℝ => z) 1 1 := hasDerivAt_id' 1
    norm_num [expUT2]
    convert ((h.exp.sub_const 1).const_mul w).div h one_ne_zero using 1 <;> first | rfl | ring
  · norm_num [elemMat, expUT2, Matrix.mul_apply, Fin.sum_univ_two]
    intro he
    have h := Real.add_one_lt_exp (x := 1) one_ne_zero
    have hz : w * (Real.exp 1 - 2) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hw h0
    · linarith

theorem upperComm (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : IsUpperTri2 A) (hb : IsUpperTri2 B) (hc : IsUpperTri2 C) (hd : IsUpperTri2 D) :
    matComm (matComm A B) (matComm C D) = 0 := by
  unfold IsUpperTri2 at ha hb hc hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matComm, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, ha, hb, hc, hd] <;> ring

theorem tracelessComm (A : Matrix (Fin 2) (Fin 2) ℝ) (ha : IsTraceless2 A) :
    ∃ (X1 Y1 X2 Y2 X3 Y3 : Matrix (Fin 2) (Fin 2) ℝ),
      IsTraceless2 X1 ∧ IsTraceless2 Y1 ∧ IsTraceless2 X2 ∧ IsTraceless2 Y2 ∧
      IsTraceless2 X3 ∧ IsTraceless2 Y3 ∧
      A = matComm X1 Y1 + matComm X2 Y2 + matComm X3 Y3 := by
  refine ⟨!![0, A 0 0; 0, 0], !![0, 0; 1, 0],
    !![1 / 2, 0; 0, -(1 / 2)], !![0, A 0 1; 0, 0],
    !![-(1 / 2), 0; 0, 1 / 2], !![0, 0; A 1 0, 0], ?_⟩
  unfold IsTraceless2 at ha
  have ha' : A 1 1 = - A 0 0 := by linarith
  simp [IsTraceless2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matComm, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Fin.sum_univ_two, ha'] <;> ring

end OMA.P_mo_285251

open OMA.P_mo_285251

theorem OMA.solution : type_of% @OMA.S_mo_285251.main := by
  refine ⟨?_, quadratic, upperExp, obstruction, upperComm, tracelessComm⟩
  intro x a b t w
  obtain ⟨h1, h2, h3⟩ := coord x a b t w
  exact ⟨h1, h2, h3, by ring⟩
