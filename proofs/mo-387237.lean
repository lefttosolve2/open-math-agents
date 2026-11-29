import OMAStatements.S_mo_387237
import Mathlib

open OMA.S_mo_387237
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_387237.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp [P]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ => Real.exp (-1 / t ^ 2)) =ᶠ[nhds x]
        fun y => (P n).eval y / y ^ (3 * n) * Real.exp (-1 / y ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using ih y hy
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun y : ℝ => (P n).eval y) ((derivative (P n)).eval x) x :=
      (P n).hasDerivAt x
    have h2 : HasDerivAt (fun y : ℝ => y ^ (3 * n)) ((3 * n : ℕ) * x ^ (3 * n - 1)) x :=
      hasDerivAt_pow (3 * n) x
    have h3 : HasDerivAt (fun y : ℝ => -1 / y ^ 2) (2 / x ^ 3) x := by
      have h := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).neg
      have e : (fun y : ℝ => -1 / y ^ 2) = fun y => -((y ^ 2)⁻¹) := by
        funext y; simp [neg_div]
      rw [e]
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    have h4 := h3.exp
    have hx3 : x ^ (3 * n) ≠ 0 := pow_ne_zero _ hx
    have h5 := (h1.div h2 hx3).mul h4
    refine (HasDerivAt.deriv h5).trans ?_
    simp only [P, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C, Pi.div_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
      field_simp
    · have e2 : x ^ (3 * n) = x ^ (3 * n - 1) * x := by
        rw [← pow_succ]; congr 1; omega
      have e : x ^ (3 * (n + 1)) = x ^ (3 * n) * x ^ 3 := by rw [← pow_add]; ring_nf
      rw [e]
      push_cast
      field_simp
      rw [e2]
      ring
