import OMAReductions.R_oeis_a177801_R1
import Mathlib

theorem nth_prime_eq (n p : ℕ) (hp : p.Prime) (h : Nat.count Nat.Prime p = n) :
    Nat.nth Nat.Prime n = p := by
  subst h
  exact Nat.nth_count hp

theorem OMA.solution : OMA.R_oeis_a177801_R1.H1 := by
  intro L hL
  refine ⟨67, ?_⟩
  intro i hi
  have h5 : i < 5 := by omega
  have e0 : Nat.nth Nat.Prime 67 = 337 := nth_prime_eq _ _ (by norm_num) (by decide +kernel)
  have e1 : Nat.nth Nat.Prime 68 = 347 := nth_prime_eq _ _ (by norm_num) (by decide +kernel)
  have e2 : Nat.nth Nat.Prime 69 = 349 := nth_prime_eq _ _ (by norm_num) (by decide +kernel)
  have e3 : Nat.nth Nat.Prime 70 = 353 := nth_prime_eq _ _ (by norm_num) (by decide +kernel)
  have e4 : Nat.nth Nat.Prime 71 = 359 := nth_prime_eq _ _ (by norm_num) (by decide +kernel)
  interval_cases i
  · rw [e0]; unfold OMA.S_oeis_a177801.Evil; decide +kernel
  · rw [e1]; unfold OMA.S_oeis_a177801.Evil; decide +kernel
  · rw [e2]; unfold OMA.S_oeis_a177801.Evil; decide +kernel
  · rw [e3]; unfold OMA.S_oeis_a177801.Evil; decide +kernel
  · rw [e4]; unfold OMA.S_oeis_a177801.Evil; decide +kernel
