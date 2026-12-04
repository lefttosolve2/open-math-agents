import OMAStatements.S_mo_377575
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace D8OrthogonalTriangular
open Complex

def A : Matrix (Fin 2) (Fin 2) ℂ := !![2*I,1;1,0]

lemma symmetric : A.transpose=A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma square_zero : (A-I • 1)*(A-I • 1)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> norm_num

lemma solution : ¬ ∃ Q U : Matrix (Fin 2) (Fin 2) ℂ,
    Q*Q.transpose=1 ∧ (∀ i j, j < i → U i j=0) ∧ A=Q*U*Q.transpose := by
  rintro ⟨Q,U,horth,hupper,hfactor⟩
  have hother : Q.transpose*Q=1 := mul_eq_one_comm.mp horth
  have hconj : Q.transpose*A*Q=U := by
    calc
      _ = (Q.transpose*Q)*U*(Q.transpose*Q) := by rw [hfactor];noncomm_ring
      _ = U := by rw [hother];simp
  have hsym : U.transpose=U := by
    rw [← hconj]
    simp [Matrix.transpose_mul,symmetric,mul_assoc]
  have h10 : U 1 0=0 := hupper 1 0 (by decide)
  have h01 : U 0 1=0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hsym
    simpa [Matrix.transpose_apply,h10] using h.symm
  have hN : U-I • 1=Q.transpose*(A-I • 1)*Q := by
    simp [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hconj,hother]
  have hN2 : (U-I • 1)*(U-I • 1)=0 := by
    rw [hN]
    calc
      _ = Q.transpose*(A-I • 1)*(Q*Q.transpose)*(A-I • 1)*Q := by noncomm_ring
      _ = Q.transpose*((A-I • 1)*(A-I • 1))*Q := by rw [horth];noncomm_ring
      _ = 0 := by rw [square_zero];simp
  have hz0 : (U 0 0-I)*(U 0 0-I)=0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hN2
    simpa [Matrix.mul_apply,Fin.sum_univ_two,h01,h10] using h
  have hz1 : (U 1 1-I)*(U 1 1-I)=0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hN2
    simpa [Matrix.mul_apply,Fin.sum_univ_two,h01,h10] using h
  have h00 : U 0 0=I := sub_eq_zero.mp ((mul_eq_zero.mp hz0).elim id id)
  have h11 : U 1 1=I := sub_eq_zero.mp ((mul_eq_zero.mp hz1).elim id id)
  have hU : U=I • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00,h01,h10,h11]
  have hA : A=I • 1 := by
    rw [hfactor,hU]
    simp [mul_smul_comm,smul_mul_assoc,horth]
  have hbad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hA
  norm_num [A] at hbad

end D8OrthogonalTriangular


theorem OMA.solution : type_of% @OMA.S_mo_377575.main := D8OrthogonalTriangular.solution
