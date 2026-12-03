import OMAStatements.S_mo_389251
import Mathlib

/-!
With `q = exp (i / 2)` one has `exp (i k) ^ j = q ^ (2 k j)` and
`(k + j) ^ 2 = 2 k j + j ^ 2 + k ^ 2`, so each term on the right equals `a j * q ^ (2 k j)`.
-/

private lemma chirp_term (q : ℂ) (hq : q ≠ 0) (c : ℂ) (k j : ℕ) :
    c * q ^ (2 * k * j) = c / q ^ (j ^ 2) * q ^ ((k + j) ^ 2) / q ^ (k ^ 2) := by
  have h2 : q ^ ((k + j) ^ 2) = q ^ (2 * k * j) * q ^ (j ^ 2) * q ^ (k ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hJ : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq
  have hK : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq
  rw [h2, eq_div_iff hK, div_mul_eq_mul_div, eq_div_iff hJ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Complex.exp (Complex.I * (k : ℂ)) ^ j =
      Complex.exp (Complex.I / 2) ^ (2 * k * j) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1]
  exact chirp_term (Complex.exp (Complex.I / 2)) (Complex.exp_ne_zero _) (a j) k j
