import OMAReductions.R_oeis_a341658_R1
-- oeis-a341658.R1.H1
-- Credit: @moopmopper

/-!
Disproof. `13 ^ 2 - 1 = 168 = 2 ^ 3 * 3 * 7` has `4 * 2 * 2 = 16` positive divisors, not `32`
(and `17 ^ 2 - 1 = 288 = 2 ^ 5 * 3 ^ 2` has `6 * 3 = 18`). So this hypothesis is false and the
reduction `oeis-a341658.R1` cannot close. The first primes `p` with `(p ^ 2 - 1).divisors.card = 32`
are `29` and `43`.
-/

theorem OMA.disproof : ¬ OMA.R_oeis_a341658_R1.H1 := by
  intro h
  have h168 : (13 ^ 2 - 1 : ℕ).divisors.card = 16 := by decide
  have h32 := h.2.1
  omega
