import OMAStatements.S_mo_389251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k hk
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hqdef : q = Complex.exp (Complex.I / 2) := rfl
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Complex.exp (Complex.I * (k : ℂ)) ^ j = q ^ (2 * k * j) := by
    rw [hqdef, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : (k + j) ^ 2 = k ^ 2 + 2 * k * j + j ^ 2 := by ring
  have hk2 : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq
  have hj2 : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq
  rw [h1, h2, pow_add, pow_add]
  field_simp
