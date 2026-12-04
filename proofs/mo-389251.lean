import OMAStatements.S_mo_389251
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-389251`

Proves Bluestein's chirp-z factorization identity: using `(k + j) ^ 2 = k ^ 2 + j ^ 2 + 2 * k * j`,
we rewrite `exp (I * k) ^ j = q ^ (2 * k * j)` for `q = exp (I / 2)` and cancel `q ^ (k ^ 2)` and
`q ^ (j ^ 2)` term by term.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : q ^ ((k + j) ^ 2) = q ^ (k ^ 2) * q ^ (j ^ 2) * q ^ (2 * k * j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hexp : Complex.exp (Complex.I * (k : ℂ)) ^ j = q ^ (2 * k * j) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hqk : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq
  have hqj : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq
  rw [hpow, hexp]
  calc
    a j * q ^ (2 * k * j)
        = a j * q ^ (2 * k * j) * q ^ (j ^ 2) / q ^ (j ^ 2) * q ^ (k ^ 2) / q ^ (k ^ 2) := by
            rw [mul_div_cancel_right₀ _ hqk, mul_div_cancel_right₀ _ hqj]
    _ = a j / q ^ (j ^ 2) * (q ^ (k ^ 2) * q ^ (j ^ 2) * q ^ (2 * k * j)) / q ^ (k ^ 2) := by
            ring
