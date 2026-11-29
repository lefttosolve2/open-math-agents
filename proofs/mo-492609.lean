import OMAStatements.S_mo_492609
import Mathlib.Tactic.Ring

open PowerSeries
open OMA.S_mo_492609

namespace MobileProof
noncomputable section

private def P (i : ℕ) : PowerSeries ℚ :=
  X * mk (fun n => (row i n : ℚ))

private lemma pzero : P 0 = X := by
  have h : mk (fun n => (row 0 n : ℚ)) = (1 : PowerSeries ℚ) := by
    ext n
    cases n <;> simp [coeff_mk, row, coeff_one]
  simp [P,h]

private lemma row_identity (i : ℕ) :
    (1-2*X)*(P (i+1)+C (row i 0 : ℚ)) = (1-X)*derivative ℚ (P i) := by
  let Q := P (i+1)+C (row i 0 : ℚ)
  let D := derivative ℚ (P i)
  change (1-2*X)*Q = (1-X)*D
  rw [sub_mul, sub_mul, one_mul, one_mul, mul_assoc, two_mul]
  ext n
  cases n with
  | zero =>
    simp [Q,D,P, coeff_zero_eq_constantCoeff_apply, coeff_derivative,
      show constantCoeff (derivative ℚ (P i)) = (row i 0 : ℚ) by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp [P,coeff_succ_X_mul,coeff_mk]]
  | succ n =>
    simp only [map_sub,map_add,coeff_succ_X_mul,Q,D,P,coeff_mk,coeff_C,
      Nat.succ_ne_zero,if_false,add_zero,coeff_derivative]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,row,carry]; ring
    | succ n =>
      simp [coeff_succ_X_mul,coeff_mk,row,carry]
      ring

private lemma composed (A : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (h : (1-2*A)*derivative ℚ A=1-A) (i : ℕ) :
    (P (i+1)).subst A + C (row i 0 : ℚ) = derivative ℚ ((P i).subst A) := by
  have ha : HasSubst A := HasSubst.of_constantCoeff_zero hA
  have hn : (1-2*A : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have hc := congrArg constantCoeff hz
    simp [hA] at hc
  apply mul_left_cancel₀ hn
  have he := congrArg (substAlgHom ha) (row_identity i)
  simp only [map_mul,map_sub,map_add,map_one,map_ofNat,substAlgHom_X] at he
  rw [derivative_subst ha, mul_left_comm, h]
  rw [mul_comm ((derivative ℚ (P i)).subst A) (1-A)]
  simpa only [coe_substAlgHom,subst_C,← PowerSeries.C_apply] using he

private lemma pconst (A : PowerSeries ℚ) (hA : constantCoeff A=0) (i : ℕ) :
    constantCoeff ((P i).subst A)=0 := by
  have ha : HasSubst A := HasSubst.of_constantCoeff_zero hA
  simp [P,subst_mul ha,subst_X ha,hA]

theorem all (A : PowerSeries ℚ) (hA : constantCoeff A = 0)
    (h : (1-2*A)*derivative ℚ A=1-A) (i : ℕ) :
    (row i 0 : ℚ) = (i+1).factorial * coeff (i+1) A := by
  have hi (j : ℕ) : derivative ℚ ((P j).subst A) = (derivative ℚ)^[j+1] A := by
    induction j with
    | zero => simp [pzero,subst_X (HasSubst.of_constantCoeff_zero hA)]
    | succ j ih =>
      rw [Function.iterate_succ_apply',←ih,←composed A hA h j]
      simp
  have he := congrArg constantCoeff (composed A hA h i)
  rw [hi,constantCoeff_iterate_derivative] at he
  simpa [pconst A hA] using he

end
end MobileProof

theorem OMA.solution : type_of% @OMA.S_mo_492609.main := MobileProof.all

