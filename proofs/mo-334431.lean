import OMAStatements.S_mo_334431
import Mathlib

/-!
Part 1: split the range of `2 * n` as `n + n` and push the composition into the product; each factor
of the translate is `X - C (a + (n + i) * d)`.
Part 2: `p.comp (X + C c)` is the Taylor shift; its `k`-th coefficient is the Hasse derivative evaluated
at `c`, computed on the monomial expansion of `p`; the terms below `k` vanish and the binomial
coefficient times `k!` gives `(k + l)! / l!`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  refine ⟨?_, ?_⟩
  · intro R _ a d n
    unfold OMA.S_mo_334431.consecutive
    rw [two_mul, Finset.prod_range_add, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_comp, X_comp, C_comp, sub_sub, ← C_add]
    congr 2
    push_cast
    ring
  · intro R _ p c n hdeg hfac k hk
    have hp := p.as_sum_range' (n + 1) (by omega)
    have hcoeff : (p.comp (X + C c)).coeff k =
        ∑ i ∈ Finset.range (n + 1), ((i.choose k : ℕ) : R) * p.coeff i * c ^ (i - k) := by
      rw [← taylor_apply, taylor_coeff]
      conv_lhs => rw [hp]
      rw [map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hasseDeriv_monomial, eval_monomial]
    rw [hcoeff, show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range k) (fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul, zero_mul]),
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n := by
      have := Finset.mem_range.mp hl
      omega
    have hlf := hfac l hl'
    have hcast : (((k + l).choose k : ℕ) : R) * (l.factorial : R) * (k.factorial : R) =
        ((k + l).factorial : R) := by
      have h := Nat.add_choose_mul_factorial_mul_factorial l k
      rw [add_comm l k] at h
      rw [← Nat.cast_mul, ← Nat.cast_mul, h]
    show (k.factorial : R) * ((((k + l).choose k : ℕ) : R) * p.coeff (k + l) * c ^ (k + l - k)) = _
    rw [Nat.add_sub_cancel_left, eq_div_iff hlf]
    linear_combination (p.coeff (k + l) * c ^ l) * hcast
