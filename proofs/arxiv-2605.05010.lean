import OMAStatements.S_arxiv_2605_05010
import Mathlib

/-!
In each case the derivative of the first integral along a solution is computed with the sum,
product, power and quotient rules, and its numerator vanishes identically as a polynomial in the
values of the solution. In the linear case the single division by 4 D is cancelled using that D
is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hd hx hy
    have hd' : 1 + 2 * x t * y t ≠ 0 := hd
    have hx' : HasDerivAt x (-y t + x t ^ 3 - x t * y t ^ 2) t := hx
    have hy' : HasDerivAt y (x t + x t ^ 2 * y t - y t ^ 3) t := hy
    have h := ((hx'.fun_pow 2).fun_add (hy'.fun_pow 2)).fun_div
      (((hx'.const_mul 2).fun_mul hy').const_add 1) hd'
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t hd hx hy
    have hd' : 1 + 4 * x t * y t ≠ 0 := hd
    have hx' : HasDerivAt x (-y t + x t ^ 3 - 3 * x t * y t ^ 2) t := hx
    have hy' : HasDerivAt y (x t + 3 * x t ^ 2 * y t - y t ^ 3) t := hy
    have h := (((hx'.fun_pow 2).fun_add (hy'.fun_pow 2)).fun_pow 2).fun_div
      (((hx'.const_mul 4).fun_mul hy').const_add 1) hd'
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t hd hx hy
    have hd' : -1 + 3 * x t ^ 2 ≠ 0 := hd
    have hx' : HasDerivAt x (-y t + 3 * x t ^ 2 * y t) t := hx
    have hy' : HasDerivAt y (x t - 2 * x t ^ 3 + 9 * x t * y t ^ 2) t := hy
    have h := ((((hx'.fun_pow 2).fun_add (hy'.fun_pow 2)).fun_sub
      ((hx'.fun_pow 4).const_mul 4)).fun_add ((hx'.fun_pow 6).const_mul 4)).fun_div
      ((((hx'.fun_pow 2).const_mul 3).const_add (-1)).fun_pow 3) (pow_ne_zero 3 hd')
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t _ hx hy
    have hd' : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := by positivity
    have hx' : HasDerivAt x (-y t - 3 * x t ^ 2 * y t) t := hx
    have hy' : HasDerivAt y (x t + 2 * x t ^ 3 - 9 * x t * y t ^ 2) t := hy
    have h := ((((hx'.fun_pow 2).fun_add (hy'.fun_pow 2)).fun_add
      ((hx'.fun_pow 4).const_mul 4)).fun_add ((hx'.fun_pow 6).const_mul 4)).fun_div
      ((((hx'.fun_pow 2).const_mul 3).const_add 1).fun_pow 3) hd'
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro A B C D ω hD _ x y t _ hx hy
    have hx' : HasDerivAt x (-A * x t - (4 * A ^ 2 + ω ^ 2) / (4 * D) * y t + B) t := hx
    have hy' : HasDerivAt y (D * x t + A * y t + C) t := hy
    have hk : (4 * A ^ 2 + ω ^ 2) / (4 * D) * (4 * D) = 4 * A ^ 2 + ω ^ 2 :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hD.ne')
    have hs := (hx'.const_mul D).fun_add (hy'.const_mul A)
    have h := ((((hs.fun_pow 2).const_mul 4).fun_add
      (((hx'.const_mul C).fun_sub (hy'.const_mul B)).const_mul (8 * D))).fun_add
      ((hy'.fun_pow 2).mul_const (ω ^ 2)))
    refine h.congr_deriv ?_
    linear_combination (-2 * y t * (D * x t + A * y t + C)) * hk
