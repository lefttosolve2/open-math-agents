import OMAStatements.S_mo_322235

open Finset Polynomial

namespace OMA_mo_322235

-- Chu–Vandermonde in the rising-binomial basis, using
-- `choose (-t) n = (-1)^n * multichoose t n`.
private theorem multichoose_add (u v : ℝ) (n : ℕ) :
    Ring.multichoose (u + v) n =
      ∑ i ∈ range (n + 1), Ring.multichoose u i * Ring.multichoose v (n - i) := by
  have sign (t : ℝ) (j : ℕ) :
      Ring.choose (-t) j = (-1 : ℝ) ^ j * Ring.multichoose t j := by
    rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  have h := Ring.add_choose_eq (r := -u) (s := -v) n (Commute.all _ _)
  rw [← neg_add, sign, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose (-u) i * Ring.choose (-v) j)] at h
  simp_rw [sign] at h
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
  rw [h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [hpow]
  ring

private theorem factorial_mul_multichoose (t : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.multichoose t n = (ascPochhammer ℝ n).eval t := by
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

private theorem differentiable_multichoose (n : ℕ) :
    Differentiable ℝ (fun t : ℝ => Ring.multichoose t n) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfun : (fun t : ℝ => Ring.multichoose t n) =
      fun t => (ascPochhammer ℝ n).eval t / (n.factorial : ℝ) := by
    funext t
    exact (eq_div_iff hn).2 (by rw [mul_comm, factorial_mul_multichoose])
  rw [hfun]
  exact (ascPochhammer ℝ n).differentiable.div_const _

-- Removing the initial factor of the rising factorial gives absorption.
private theorem multichoose_succ (t : ℝ) (n : ℕ) :
    Ring.multichoose t (n + 1) = t * (Ring.multichoose (t + 1) n / (n + 1)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := factorial_mul_multichoose t (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_left,
    eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
    ← factorial_mul_multichoose] at h
  rw [← mul_div_assoc]
  apply (eq_div_iff hs).2
  apply mul_left_cancel₀ hn
  linear_combination h

private theorem hasDerivAt_multichoose_zero (i : ℕ) (hi : 0 < i) :
    HasDerivAt (fun t : ℝ => Ring.multichoose t i) (1 / (i : ℝ)) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp_rw [Nat.cast_succ, multichoose_succ]
  have hc : DifferentiableAt ℝ (fun t : ℝ => Ring.multichoose (t + 1) n / ((n : ℝ) + 1)) 0 :=
    Differentiable.differentiableAt
      (((differentiable_multichoose n).comp (differentiable_id.add_const 1)).div_const _)
  simpa [Ring.multichoose_one, id] using (hasDerivAt_id (0 : ℝ)).fun_mul hc.hasDerivAt

-- Darij Grinberg's argument via Chu–Vandermonde and absorption
-- (https://math.stackexchange.com/a/2974977), in the rising-binomial basis.
private theorem hasDerivAt_multichoose (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Ring.multichoose y n)
      (∑ i ∈ Icc 1 n, (1 / (i : ℝ)) * Ring.multichoose t (n - i)) t := by
  have hs : range (n + 1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hexpand : (fun y : ℝ => Ring.multichoose y n) =
      fun y => Ring.multichoose t n +
        ∑ i ∈ Icc 1 n, Ring.multichoose (y - t) i * Ring.multichoose t (n - i) := by
    funext y
    conv_lhs => rw [← sub_add_cancel y t, multichoose_add, hs, sum_insert (by simp)]
    simp
  rw [hexpand]
  apply HasDerivAt.const_add
  refine HasDerivAt.fun_sum fun i hi => ?_
  have hshift : HasDerivAt (fun y : ℝ => y - t) 1 t := (hasDerivAt_id t).sub_const t
  have hd := hasDerivAt_multichoose_zero i (mem_Icc.mp hi).1
  simpa only [Function.comp_def, mul_one] using
    (hd.comp_of_eq t hshift (sub_self t).symm).mul_const (Ring.multichoose t (n - i))

end OMA_mo_322235

open OMA_mo_322235 in
theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  have hshift : HasDerivAt (fun y : ℝ => y - k + 1) 1 x :=
    ((hasDerivAt_id x).sub_const (k : ℝ)).add_const 1
  have hd := (hasDerivAt_multichoose k (x - k + 1)).comp x hshift
  rw [mul_one] at hd
  change HasDerivAt (fun y : ℝ => Ring.choose y k) _ x at hd
  rw [hd.deriv]
  refine sum_congr rfl fun i hi => ?_
  rw [Ring.choose, Nat.cast_sub (mem_Icc.mp hi).2]
  rw [show x - (i : ℝ) - ((k : ℝ) - i) + 1 = x - k + 1 by ring]
