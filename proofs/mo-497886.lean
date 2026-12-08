import OMAStatements.S_mo_497886
import Mathlib
open OMA.S_mo_497886 Real
private theorem ortho : ∀ i j, avg (fun x => h i x * h j x) = if i = j then 1 else 0 := by
  have e (a b : ℝ) : √2*a*(√2*b) = 2*(a*b) := by linear_combination (a*b) * Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [avg,h, e, ← sq, mul_comm (cos _) (sin _), integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, intervalIntegral.integral_const_mul, Real.pi_ne_zero]
theorem OMA.solution : type_of% @OMA.S_mo_497886.main := by
  refine ⟨ortho, ?_, ?_⟩
  · intro a; refine ⟨!![1,0,0; 0,cos a,-sin a; 0,sin a,cos a], ?_⟩
    intro i x; fin_cases i <;> simp [Fin.sum_univ_succ,h,cos_add,sin_add] <;> ring
  · intro H
    have q := H ![-1,-1,1] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.prod_univ_succ]) 0 0 0
    norm_num [T,avg,h,Real.pi_ne_zero] at q
