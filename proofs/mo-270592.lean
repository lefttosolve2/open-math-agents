import OMAStatements.S_mo_270592

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace OMA.X_mo_270592

open NormedSpace ContinuousLinearMap

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private noncomputable def leftMul (a : A) : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A a

private noncomputable def rightMul (a : A) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip a

private theorem left_pow (a x : A) (n : ℕ) : (leftMul a ^ n) x = a^n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    change a*(a^n*x) = a*a^n*x
    rw [mul_assoc]

private theorem right_pow (a x : A) (n : ℕ) : (rightMul a ^ n) x = x * a^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
    change x*a^n*a = x*(a^n*a)
    rw [mul_assoc]

private theorem exp_left (a x : A) : exp (leftMul a) x = exp a * x := by
  have hl := (exp_series_hasSum_exp' (𝕂 := ℝ) (leftMul a)).mapL
    (ContinuousLinearMap.apply ℝ A x)
  have hr := (exp_series_hasSum_exp' (𝕂 := ℝ) a).mapL (rightMul x)
  simp only [map_smul, ContinuousLinearMap.apply_apply, left_pow] at hl
  change HasSum (fun n : ℕ => (((n.factorial:ℝ)⁻¹) • a^n) * x) (exp a * x) at hr
  simp only [smul_mul_assoc] at hr
  exact hl.unique hr

private theorem exp_right (a x : A) : exp (rightMul a) x = x * exp a := by
  have hl := (exp_series_hasSum_exp' (𝕂 := ℝ) (rightMul a)).mapL
    (ContinuousLinearMap.apply ℝ A x)
  have hr := (exp_series_hasSum_exp' (𝕂 := ℝ) a).mapL (leftMul x)
  simp only [map_smul, ContinuousLinearMap.apply_apply, right_pow] at hl
  change HasSum (fun n : ℕ => x * (((n.factorial:ℝ)⁻¹) • a^n)) (x * exp a) at hr
  simp only [mul_smul_comm] at hr
  exact hl.unique hr

theorem result : type_of% @OMA.S_mo_270592.main := by
  intro A _ _ _ a b
  let T := rightMul a + leftMul a
  have hc : Commute (rightMul a) (leftMul a) := by
    refine DFunLike.ext _ _ fun x => ?_
    change (a*x)*a = a*(x*a)
    exact mul_assoc _ _ _
  have hT : ⇑T = (fun x : A => x*a + a*x) := rfl
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ A b)
  simp only [map_smul, ContinuousLinearMap.apply_apply, FunLike.coe_pow_eq_iterate, hT] at h
  have hval : exp T b = exp a * b * exp a := by
    dsimp only [T]
    have hball (f : A →L[ℝ] A) :
        f ∈ Metric.eball (0 : A →L[ℝ] A) (expSeries ℝ (A →L[ℝ] A)).radius :=
      (expSeries_radius_eq_top ℝ (A →L[ℝ] A)).symm ▸ edist_lt_top _ _
    rw [exp_add_of_commute_of_mem_ball hc (hball _) (hball _), mul_apply_eq_comp,
      exp_right, exp_left]
  rwa [hval] at h

end OMA.X_mo_270592

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := OMA.X_mo_270592.result
