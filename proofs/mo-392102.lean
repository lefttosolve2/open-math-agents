import OMAStatements.S_mo_392102
import Mathlib

open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  open OMA.S_mo_392102 Matrix Module Finset in
  intro S R _ _ d b σ
  let A := embeddingMatrix b σ
  let B := b.baseChange R
  have hEval (u : R ⊗[ℤ] S) : evaluateAll b σ u = A *ᵥ (B.repr u : Fin d → R) := by
    funext i
    simp [evaluateAll,A,embeddingMatrix,B,Basis.constr_apply_fintype,mulVec,dotProduct,mul_comm]
  constructor
  · intro r s i
    rw [hEval]
    simp only [mulVec,dotProduct,A,embeddingMatrix,of_apply,B,Basis.baseChange_repr_tmul,zsmul_eq_mul]
    have hS : (∑ j, (b.repr s j : R) * σ i (b j)) = σ i s := by
      calc
        _ = ∑ j, σ i (b.repr s j • b j) := by
          apply sum_congr rfl
          intro j _
          rw [map_zsmul,zsmul_eq_mul]
        _ = _ := by rw [← map_sum,b.sum_repr]
    rw [← hS,sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  · intro hd y
    constructor
    · rintro ⟨u,rfl⟩ i
      rw [hEval,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
      exact dvd_mul_right _ _
    · intro h
      choose v hv using h
      let u : R ⊗[ℤ] S := B.equivFun.symm v
      have hU : (B.repr u : Fin d → R) = v := B.equivFun.apply_symm_apply v
      have he : A.adjugate *ᵥ y = A.det • v := by
        ext i
        exact hv i
      have he' := congrArg (fun w => A *ᵥ w) he
      rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,mulVec_smul] at he'
      refine ⟨u,?_⟩
      rw [hEval,hU]
      funext i
      exact hd (congrFun he'.symm i)
