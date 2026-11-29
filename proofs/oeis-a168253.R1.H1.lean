import OMAReductions.R_oeis_a168253_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  unfold OMA.R_oeis_a168253_R1.H1 OMA.S_oeis_a168253.good
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hc]
  have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  have h3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
  simp only [h1, h3]
  norm_num
