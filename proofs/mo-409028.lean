import OMAStatements.S_mo_409028
import Mathlib

namespace OMA.P409028

open Complex Polynomial Finset

theorem expand {N : ℕ} (θ : Fin N → ℝ) :
    (∏ j, (C (Complex.cos (θ j)) + C (Complex.sin (θ j) * I) * X) : ℂ[X]) =
      ∑ A ∈ (univ : Finset (Fin N)).powerset,
        C (I ^ A.card * ((∏ i ∈ A, Complex.sin (θ i)) * ∏ i ∈ Aᶜ, Complex.cos (θ i))) *
          X ^ A.card := by
  rw [show (∏ j, (C (Complex.cos (θ j)) + C (Complex.sin (θ j) * I) * X) : ℂ[X]) =
      ∏ j, (C (Complex.sin (θ j) * I) * X + C (Complex.cos (θ j))) from
      prod_congr rfl (fun j _ => add_comm _ _), prod_add]
  refine sum_congr rfl (fun A _ => ?_)
  rw [← compl_eq_univ_sdiff]
  simp only [prod_mul_distrib, prod_const, map_mul, map_pow, map_prod]
  ring

theorem zall {N : ℕ} (θ : Fin N → ℝ) (h : ∑ i, θ i = Real.pi) :
    ∏ j, (Complex.cos (θ j) + Complex.sin (θ j) * I) = -1 := by
  have hz : ∀ j, Complex.cos (θ j) + Complex.sin (θ j) * I = exp (θ j * I) :=
    fun j => (exp_mul_I _).symm
  simp only [hz]
  rw [← exp_sum, ← sum_mul, ← ofReal_sum, h, exp_pi_mul_I]

theorem evalF {N : ℕ} (θ : Fin N → ℝ) (h : ∑ i, θ i = Real.pi) :
    eval 1 (∏ j, (C (Complex.cos (θ j)) + C (Complex.sin (θ j) * I) * X) : ℂ[X]) = -1 := by
  rw [eval_prod]
  simp only [eval_add, eval_C, eval_mul, eval_X, mul_one]
  exact zall θ h

theorem evalD {N : ℕ} (θ : Fin N → ℝ) (h : ∑ i, θ i = Real.pi) :
    eval 1 (derivative (∏ j, (C (Complex.cos (θ j)) + C (Complex.sin (θ j) * I) * X) : ℂ[X])) =
      ∑ j, (-(Complex.sin (θ j)) ^ 2 - Complex.sin (θ j) * Complex.cos (θ j) * I) := by
  rw [derivative_prod_finset, eval_finset_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_prod]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add, mul_one,
    zero_mul, eval_add, eval_C, eval_mul, eval_X]
  have hp := prod_erase_mul univ (fun k => Complex.cos (θ k) + Complex.sin (θ k) * I) (mem_univ j)
  rw [zall θ h] at hp
  have hpy := Complex.cos_sq_add_sin_sq (θ j : ℂ)
  have hz : (Complex.cos (θ j) + Complex.sin (θ j) * I) * (Complex.cos (θ j) - Complex.sin (θ j) * I)
      = 1 := by
    linear_combination hpy - (Complex.sin (θ j)) ^ 2 * I_sq
  have hQ : (∏ k ∈ univ.erase j, (Complex.cos (θ k) + Complex.sin (θ k) * I)) =
      -(Complex.cos (θ j) - Complex.sin (θ j) * I) := by
    calc (∏ k ∈ univ.erase j, (Complex.cos (θ k) + Complex.sin (θ k) * I))
        = (∏ k ∈ univ.erase j, (Complex.cos (θ k) + Complex.sin (θ k) * I)) *
          ((Complex.cos (θ j) + Complex.sin (θ j) * I) *
            (Complex.cos (θ j) - Complex.sin (θ j) * I)) := by rw [hz, mul_one]
      _ = ((∏ k ∈ univ.erase j, (Complex.cos (θ k) + Complex.sin (θ k) * I)) *
          (Complex.cos (θ j) + Complex.sin (θ j) * I)) *
            (Complex.cos (θ j) - Complex.sin (θ j) * I) := by ring
      _ = -(Complex.cos (θ j) - Complex.sin (θ j) * I) := by rw [hp]; ring
  rw [hQ]
  linear_combination (Complex.sin (θ j)) ^ 2 * I_sq

theorem evalE2 {N : ℕ} (c : Finset (Fin N) → ℂ) :
    eval 1 (∑ A ∈ (univ : Finset (Fin N)).powerset, C (c A) * X ^ A.card) =
      ∑ A ∈ (univ : Finset (Fin N)).powerset, c A := by
  simp [eval_finset_sum]

theorem evalD2 {N : ℕ} (c : Finset (Fin N) → ℂ) :
    eval 1 (derivative (∑ A ∈ (univ : Finset (Fin N)).powerset, C (c A) * X ^ A.card)) =
      ∑ A ∈ (univ : Finset (Fin N)).powerset, c A * A.card := by
  simp [eval_finset_sum, derivative_X_pow]

theorem t2 (n : ℕ) (p : ℝ) :
    (if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) * p else 0) =
      -((n : ℝ) * p * (I ^ n).re) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hI : I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [pow_mul, I_sq]; push_cast; ring
    rw [hI, ofReal_re]
    rcases m with _ | m
    · simp
    · rw [if_pos ⟨even_two_mul _, by omega⟩, show (2 * (m + 1) - 2) / 2 = m by omega]
      ring
  · have hI : I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * I := by
      rw [pow_succ, pow_mul, I_sq]; push_cast; ring
    rw [if_neg (fun h => (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)) h.1), hI,
      re_ofReal_mul, I_re]
    ring

theorem t3 (n : ℕ) (p : ℝ) :
    (if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) * p else 0) =
      -(((n : ℝ) - 1) * p * (I ^ n).im) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hI : I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [pow_mul, I_sq]; push_cast; ring
    rw [if_neg (fun h => (Nat.not_odd_iff_even.mpr (even_two_mul m)) h.1), hI, ofReal_im]
    ring
  · have hI : I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * I := by
      rw [pow_succ, pow_mul, I_sq]; push_cast; ring
    rw [hI, im_ofReal_mul, I_im]
    rcases m with _ | m
    · simp
    · rw [if_pos ⟨odd_two_mul_add_one _, by omega⟩,
        show (2 * (m + 1) + 1 - 3) / 2 = m by omega]
      ring

end OMA.P409028

open OMA.P409028 OMA.S_mo_409028 Complex Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_409028.main := by
  intro N θ h
  have hP : ∀ A : Finset (Fin N), ((P θ A : ℝ) : ℂ) =
      (∏ i ∈ A, Complex.sin (θ i)) * ∏ i ∈ Aᶜ, Complex.cos (θ i) := by
    intro A; simp [P]
  have hE : ∑ A ∈ (univ : Finset (Fin N)).powerset,
      I ^ A.card * ((∏ i ∈ A, Complex.sin (θ i)) * ∏ i ∈ Aᶜ, Complex.cos (θ i)) = -1 := by
    rw [← evalE2, ← OMA.P409028.expand, evalF θ h]
  have hD : ∑ A ∈ (univ : Finset (Fin N)).powerset,
      I ^ A.card * ((∏ i ∈ A, Complex.sin (θ i)) * ∏ i ∈ Aᶜ, Complex.cos (θ i)) * A.card =
        ∑ j, (-(Complex.sin (θ j)) ^ 2 - Complex.sin (θ j) * Complex.cos (θ j) * I) := by
    rw [← evalD2, ← OMA.P409028.expand, evalD θ h]
  simp only [← hP, powerset_univ] at hE hD
  have hR : ∑ j, (-(Complex.sin (θ j)) ^ 2 - Complex.sin (θ j) * Complex.cos (θ j) * I) =
      ((∑ j, -(Real.sin (θ j)) ^ 2 : ℝ) : ℂ) +
        ((∑ j, -(Real.sin (θ j) * Real.cos (θ j)) : ℝ) : ℂ) * I := by
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hR] at hD
  have hE' : ∑ A : Finset (Fin N), ((P θ A : ℝ) : ℂ) * I ^ A.card = -1 := by
    rw [← hE]; exact sum_congr rfl (fun A _ => by ring)
  have hD' : ∑ A : Finset (Fin N), ((P θ A * A.card : ℝ) : ℂ) * I ^ A.card =
      ((∑ j, -(Real.sin (θ j)) ^ 2 : ℝ) : ℂ) +
        ((∑ j, -(Real.sin (θ j) * Real.cos (θ j)) : ℝ) : ℂ) * I := by
    rw [← hD]; exact sum_congr rfl (fun A _ => by push_cast; ring)
  have hEi := congrArg Complex.im hE'
  have hDr := congrArg Complex.re hD'
  have hDi := congrArg Complex.im hD'
  simp only [im_sum, re_sum, im_ofReal_mul, re_ofReal_mul] at hEi hDr hDi
  simp only [add_im, add_re, ofReal_im, ofReal_re, mul_im, mul_re, I_re, I_im, neg_im, one_im,
    mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at hEi hDr hDi
  constructor
  · unfold f3
    rw [sum_filter, sum_congr rfl (fun A _ => t3 A.card (P θ A))]
    rw [show ∑ A : Finset (Fin N), -(((A.card : ℝ) - 1) * P θ A * (I ^ A.card).im) =
        -(∑ A : Finset (Fin N), P θ A * A.card * (I ^ A.card).im) +
          ∑ A : Finset (Fin N), P θ A * (I ^ A.card).im by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun A _ => by ring)]
    rw [hDi, hEi, mul_sum, sum_neg_distrib]
    simp only [neg_neg, add_zero]
    exact sum_congr rfl (fun j _ => by rw [Real.sin_two_mul]; ring)
  · unfold f2
    rw [sum_filter, sum_congr rfl (fun A _ => t2 A.card (P θ A))]
    rw [show ∑ A : Finset (Fin N), -((A.card : ℝ) * P θ A * (I ^ A.card).re) =
        -(∑ A : Finset (Fin N), P θ A * A.card * (I ^ A.card).re) by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun A _ => by ring)]
    rw [hDr, sum_neg_distrib, neg_neg]
