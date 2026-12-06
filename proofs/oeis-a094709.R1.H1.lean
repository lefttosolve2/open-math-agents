import OMAReductions.R_oeis_a094709_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n h1 h3
  have e1 : OMA.S_oeis_a094709.primorial 1 = 2 := by
    simp [OMA.S_oeis_a094709.primorial, Nat.nth_prime_zero_eq_two]
  have e2 : OMA.S_oeis_a094709.primorial 2 = 6 := by
    simp [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
  have e3 : OMA.S_oeis_a094709.primorial 3 = 30 := by
    simp [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  interval_cases n
  · exact ⟨0, by rw [e1]; norm_num, by rw [e1]; norm_num, by rw [e1]; norm_num⟩
  · exact ⟨1, by rw [e2]; norm_num, by rw [e2]; norm_num, by rw [e2]; norm_num⟩
  · exact ⟨1, by rw [e3]; norm_num, by rw [e3]; norm_num, by rw [e3]; norm_num⟩
