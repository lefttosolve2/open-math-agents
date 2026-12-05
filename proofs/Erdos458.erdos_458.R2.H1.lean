import OMAReductions.R_Erdos458_erdos_458_R2
import Mathlib

-- Step Erdos458.erdos_458.R2.H1: the first two primes are 2 and 3, so the claim reads lcm(1, 2) < 2 * lcm(1, 2).


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2.H1 := by
  have e : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun n => propext Nat.prime_iff.symm
  unfold OMA.R_Erdos458_erdos_458_R2.H1
  rw [e, Nat.nth_prime_zero_eq_two, show (0 + 1 : ℕ) = 1 from rfl, Nat.nth_prime_one_eq_three]
  unfold Erdos458.lcm_upto
  decide
