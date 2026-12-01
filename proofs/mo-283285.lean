import OMAStatements.S_mo_283285
import Mathlib

open OMA.S_mo_283285

lemma e0 : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := rfl
lemma e1 : (finSumFinEquiv.symm (⟨1, by omega⟩ : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := rfl
lemma e2 : (finSumFinEquiv.symm (⟨2, by omega⟩ : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inr 0 := rfl
lemma e3 : (finSumFinEquiv.symm (⟨3, by omega⟩ : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inr 1 := rfl

lemma n0 : (finSumFinEquiv.symm (0 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := rfl
lemma n1 : (finSumFinEquiv.symm (1 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := rfl
lemma n2 : (finSumFinEquiv.symm (2 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inr 0 := rfl
lemma n3 : (finSumFinEquiv.symm (3 : Fin (2+2)) : Fin 2 ⊕ Fin 2) = Sum.inr 1 := rfl

noncomputable def mA : Square 2 := !![-2, -1; -1, -2]
noncomputable def mB : Square 2 := !![-2, -2; -2, -2]
noncomputable def mC : Square 2 := !![0, 1; 1, 0]
noncomputable def mD : Square 2 := !![0, -1; -1, 0]

lemma detC (x : ℝ) : detAt (block mA mB mC) x = (x^2 + 2*x + 13) * (x + 1)^2 := by
  have hM : x • (1 : Square (2+2)) - block mA mB mC =
      !![x+2, 1, 2, 2; 1, x+2, 2, 2; -2, -2, x, -1; -2, -2, -1, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, e0, e1, e2, e3, n0, n1, n2, n3, mA, mB, mC, Matrix.one_apply] <;> ring
  unfold detAt
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

lemma detD (x : ℝ) : detAt (block mA mB mD) x = (x^2 + 4*x + 19) * (x^2 - 1) := by
  have hM : x • (1 : Square (2+2)) - block mA mB mD =
      !![x+2, 1, 2, 2; 1, x+2, 2, 2; -2, -2, x, 1; -2, -2, 1, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, e0, e1, e2, e3, n0, n1, n2, n3, mA, mB, mD, Matrix.one_apply] <;> ring
  unfold detAt
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

lemma ttA : TridiagonalToeplitz mA := ⟨-2, -1, -1, by intro i j; fin_cases i <;> fin_cases j <;> simp [mA]⟩
lemma ttB : TridiagonalToeplitz mB := ⟨-2, -2, -2, by intro i j; fin_cases i <;> fin_cases j <;> simp [mB]⟩
lemma ttC : TridiagonalToeplitz mC := ⟨0, 1, 1, by intro i j; fin_cases i <;> fin_cases j <;> simp [mC]⟩
lemma ttD : TridiagonalToeplitz mD := ⟨0, -1, -1, by intro i j; fin_cases i <;> fin_cases j <;> simp [mD]⟩

theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2, mA, mB, mC, mD, -1, 1, ttA, ttB, ttC, ttD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp [mA, Matrix.det_fin_two]; norm_num
  · rw [Commute, SemiconjBy, mA, mB, Matrix.mul_fin_two, Matrix.mul_fin_two]; norm_num
  · rw [Commute, SemiconjBy, mA, mC, Matrix.mul_fin_two, Matrix.mul_fin_two]; norm_num
  · rw [Commute, SemiconjBy, mB, mC, Matrix.mul_fin_two, Matrix.mul_fin_two]; norm_num
  · rw [Commute, SemiconjBy, mA, mD, Matrix.mul_fin_two, Matrix.mul_fin_two]; norm_num
  · rw [Commute, SemiconjBy, mB, mD, Matrix.mul_fin_two, Matrix.mul_fin_two]; norm_num
  · intro x
    simp [detAt, Matrix.det_fin_two, mC, mD, Matrix.one_apply]
  · refine ⟨by rw [Set.mem_setOf_eq, detC]; ring, fun x hx => ?_⟩
    rw [Set.mem_setOf_eq, detC] at hx
    rcases mul_eq_zero.mp hx with h | h
    · nlinarith [sq_nonneg (x + 1)]
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
  · refine ⟨by rw [Set.mem_setOf_eq, detD]; ring, fun x hx => ?_⟩
    rw [Set.mem_setOf_eq, detD] at hx
    rcases mul_eq_zero.mp hx with h | h
    · nlinarith [sq_nonneg (x + 2)]
    · nlinarith [sq_nonneg (x - 1)]
