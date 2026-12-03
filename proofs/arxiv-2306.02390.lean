import OMAStatements.S_arxiv_2306_02390

open OMA.S_arxiv_2306_02390

namespace OMA.X_arxiv_2306_02390

def Y2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

theorem y2 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : ybar F * ybar F = Y2 F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem y3 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : Y2 F * ybar F = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

def f : Fin 3 ⊕ (Fin 3 ⊕ Fin 3) → Fin 9 :=
  Sum.elim ![0, 1, 2] (Sum.elim ![3, 4, 7] ![5, 6, 8])

theorem f_bij : Function.Bijective f := by decide

noncomputable def e : Fin 3 ⊕ (Fin 3 ⊕ Fin 3) ≃ Fin 9 := Equiv.ofBijective f f_bij

theorem blocks (F : Type) [Field F] : (ybar F).submatrix e e =
    Matrix.fromBlocks !![0, 0, 1; 1, 0, 0; 0, 1, 0] 0 0
      (Matrix.fromBlocks !![0, 0, 1; 1, 0, 0; 0, 1, 0] 0 0
        !![-1, 1, 0; -2, 1, -2; 0, -1/2, 0]) := by
  ext (i|i|i) (j|j|j) <;> fin_cases i <;> fin_cases j <;> rfl

theorem det1 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : (ybar F).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self e, blocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  field_simp

def XJ (F : Type) [Field F] (a : F) : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, a / 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2 / a]

def YJ (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -2]

theorem xJ1 (F : Type) [Field F] (a : F) : (xbar F a).transpose * J F = XJ F a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xbar, J, XJ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xJ2 (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) : XJ F a * xbar F a = J F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xbar, J, XJ, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

theorem yJ1 (F : Type) [Field F] : (ybar F).transpose * J F = YJ F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ybar, J, YJ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yJ2 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : YJ F * ybar F = J F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ybar, J, YJ, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem xJ (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  rw [xJ1, xJ2 F h2 a ha]

theorem yJ (F : Type) [Field F] (h2 : (2:F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  rw [yJ1, yJ2 F h2]

theorem tr (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, xbar, ybar, Matrix.mul_apply, Fin.sum_univ_succ]
  field_simp

end OMA.X_arxiv_2306_02390

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  refine ⟨?_, ?_, OMA.X_arxiv_2306_02390.det1 F h2, OMA.X_arxiv_2306_02390.xJ F h2 a ha,
    OMA.X_arxiv_2306_02390.yJ F h2, OMA.X_arxiv_2306_02390.tr F h2 a ha⟩
  · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp
  · rw [pow_succ, sq, OMA.X_arxiv_2306_02390.y2 F h2, OMA.X_arxiv_2306_02390.y3 F h2]
