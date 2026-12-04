import OMAStatements.S_arxiv_2310_15359
import Mathlib

/-!
Each term of the perturbed sum is `smoothAbs ν (c + a * t)` with `c` the unperturbed difference and
`a ∈ {-1, 0, 1}`; its derivative at `0` is `a * smoothSlope ν c` (chain rule for the square root).
Summing, only the road `r₀` contributes, through the differences `j = k - 1` (if `0 < k`) and
`j = k` (if `k < n`).
-/

open OMA.S_arxiv_2310_15359 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  have hgen : ∀ c a : ℝ, HasDerivAt (fun t => smoothAbs ν (c + a * t)) (a * smoothSlope ν c) 0 := by
    intro c a
    have h1 : HasDerivAt (fun t : ℝ => c + a * t) a 0 :=
      (((hasDerivAt_id (0:ℝ)).const_mul a).const_add c).congr_deriv (mul_one a)
    have h2 : HasDerivAt (fun t : ℝ => (c + a * t) ^ 2 + ν ^ 2) (2 * c * a) 0 :=
      ((h1.fun_pow 2).add_const (ν ^ 2)).congr_deriv (by norm_num)
    have hpos : (c + a * 0) ^ 2 + ν ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hν 2)).ne'
    have hs : √(c ^ 2 + ν ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg c) (pow_pos hν 2))).ne'
    refine (h2.sqrt hpos).congr_deriv ?_
    rw [mul_zero, add_zero, smoothSlope, smoothAbs, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
      mul_div_assoc', mul_comm a c]
  have hterm : ∀ (r : R) (j : ℕ), HasDerivAt
      (fun t : ℝ => smoothAbs ν ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) -
        (u r j + if r = r₀ ∧ j = k then t else 0)))
      (((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then 1 else 0)) *
        smoothSlope ν (u r (j + 1) - u r j)) 0 := by
    intro r j
    convert hgen (u r (j + 1) - u r j)
      ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then 1 else 0)) using 1
    funext t
    congr 1
    split_ifs <;> ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun r _ => HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => hterm r j))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr])
    (fun h => absurd (Finset.mem_univ r₀) h)]
  simp only [true_and, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  congr 1
  cases k with
  | zero => simp
  | succ m =>
    have hm : m < n := by omega
    simp [hm]
