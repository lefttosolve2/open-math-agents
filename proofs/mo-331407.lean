import OMAStatements.S_mo_331407
import Mathlib

open OMA.S_mo_331407
open scoped ContDiff

private theorem iter_comp_mul (g : ℝ → ℝ) (t : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x => g (t * x)) u = t ^ k * iteratedDeriv k g (t * u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have he := funext ih
    simp only [iteratedDeriv_succ, he, deriv_const_mul_field',
      deriv_comp_mul_left, pow_succ']
    ring

theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u _ ht ht' hu hu'
  have hd : 0 < 1 - u * t := by
    nlinarith [mul_lt_mul_of_pos_right ht' hu]
  have hp (k : ℕ) :
      iteratedDeriv k (fun x : ℝ => (1 - x) ^ n) u = pTerm n k u := by
    rw [congrFun (iteratedDeriv_comp_const_sub k (fun x : ℝ => x ^ n) 1) u]
    simp [pTerm, mul_assoc]
  have hl (k : ℕ) :
      iteratedDeriv k (fun x : ℝ => Real.log (1 - x)) u = logTerm k u := by
    rw [iteratedDeriv_comp_const_sub]
    cases k with
    | zero => simp [logTerm]
    | succ k =>
      simp only [smul_eq_mul, logTerm, iteratedDeriv_succ',
        Real.deriv_log', iteratedDeriv_eq_iterate]
      rw [iter_deriv_inv]
  have hq (k : ℕ) :
      iteratedDeriv k (fun x : ℝ => (1 - x * t) ^ (-(n + 1 : ℤ))) u =
        denTerm n k t u := by
    simp only [mul_comm (_ : ℝ) t]
    rw [iter_comp_mul (fun x : ℝ => (1 - x) ^ (-(n + 1 : ℤ))),
      congrFun (iteratedDeriv_comp_const_sub k (fun x : ℝ => x ^ (-(n + 1 : ℤ))) 1)
        (t * u)]
    simp only [smul_eq_mul, iteratedDeriv_eq_iterate, iter_deriv_zpow,
      denTerm, mul_comm t u, Int.cast_neg]
  have hf : f n t = (fun x : ℝ => ((1 - x) ^ n * Real.log (1 - x)) *
      (1 - x * t) ^ (-(n + 1 : ℤ))) := by
    funext x
    unfold f
    rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, div_eq_mul_inv]
  have hP (k : ℕ) : ContDiffAt ℝ k (fun x : ℝ => (1 - x) ^ n) u := by fun_prop
  have hL (k : ℕ) : ContDiffAt ℝ k (fun x : ℝ => Real.log (1 - x)) u := by
    apply ContDiffAt.log (by fun_prop)
    linarith
  have hD : ContDiffAt ℝ n (fun x : ℝ => (1 - x * t) ^ (-(n + 1 : ℤ))) u := by
    have he : (fun x : ℝ => (1 - x * t) ^ (-(n + 1 : ℤ))) =
        (fun x : ℝ => ((1 - x * t) ^ (n + 1))⁻¹) := by
      funext x
      rw [zpow_neg, ← Int.natCast_succ, zpow_natCast]
    rw [he]
    exact (show ContDiffAt ℝ n (fun x : ℝ => (1 - x * t) ^ (n + 1)) u from by fun_prop).inv
      (pow_ne_zero _ hd.ne')
  rw [hf, iteratedDeriv_fun_mul (ContDiffAt.mul (hP n) (hL n)) hD]
  simp_rw [iteratedDeriv_fun_mul (hP _) (hL _), hp, hl, hq]
  rw [bound]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) *
            (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
              denTerm n (n - i) t u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.abs_sum_le_sum_abs _ _
