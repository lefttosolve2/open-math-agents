import OMAReductions.R_oeis_a247938_R1
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

open OMA.S_oeis_a247938 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  have h11 : Nat.Prime 11 := by decide
  have hcount : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth : Nat.nth Nat.Prime 4 = 11 := by
    simpa [hcount] using Nat.nth_count h11
  have hp : prime 5 = 11 := by
    simp [prime, hnth]
  have h23 : Nat.Prime 23 := by decide
  have h89 : Nat.Prime 89 := by decide
  have hcop : Nat.Coprime 23 89 := by decide
  have hsig : sigma 1 (2 ^ 11 - 1) = 2160 := by
    have hfac : 2 ^ 11 - 1 = 23 * 89 := by norm_num
    rw [hfac, sigma_one_apply, Nat.Coprime.sum_divisors_mul hcop, h23.divisors, h89.divisors]
    simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 23), Finset.sum_pair (by decide : (1 : ℕ) ≠ 89)]
  unfold OMA.R_oeis_a247938_R1.H1 ratio
  rw [hp, hsig]
  norm_num
