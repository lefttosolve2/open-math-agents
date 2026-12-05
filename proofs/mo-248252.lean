import OMAStatements.S_mo_248252

open Polynomial Set Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  classical
  intro S hS
  let P : ℝ[X] := ∏ y ∈ S, (X - C y)
  let Q : ℝ[X] := X + P
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,zero_sub]
    exact prod_ne_zero_iff.mpr fun y hy => neg_ne_zero.mpr (hS hy).1.ne'
  have hQ0 : Q.coeff 0 ≠ 0 := by simpa [Q,coeff_add] using hP0
  let a (n : ℕ) : ℝ := if n = 0 then 1 else 0
  let b (n : ℕ) : ℝ := Q.coeff n
  refine ⟨fun _ => 1,fun x => Q.eval x/x,a,b,by simp [a],hQ0,?_,?_⟩
  · intro x hx
    constructor
    · have hh : HasSum (fun n : ℕ => a n*x^(n:ℝ)) (a 0*x^((0:ℕ):ℝ)) :=
        hasSum_single 0 (fun n hn => by simp [a,hn])
      simpa [a] using hh
    · have hxe : 0 < x := hx.1
      have he (n : ℕ) : x^((n:ℝ)-1) = x^n/x := by
        rw [Real.rpow_sub hxe,Real.rpow_natCast,Real.rpow_one]
      have hsum : HasSum (fun n : ℕ => Q.coeff n*x^n) (Q.eval x) := by
        rw [eval_eq_sum_range]
        apply hasSum_sum_of_ne_finset_zero
        intro n hn
        rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn),zero_mul]
      exact (show HasSum (fun n : ℕ => Q.coeff n*x^n/x) _ from hsum.div_const x)
        |>.congr (fun n => by simp [b,he,mul_div_assoc])
  · intro x hx
    have he : P.eval x = 0 := by
      simp only [P,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero hx (sub_self x)
    simp [Q,he,((hS hx).1.ne')]
