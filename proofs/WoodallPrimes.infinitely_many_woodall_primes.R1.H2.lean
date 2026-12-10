import OMAReductions.R_WoodallPrimes_infinitely_many_woodall_primes_R1
import Mathlib

/-! The reduction file itself proves this hypothesis as `transfer_is_proved`. -/

theorem OMA.solution : OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1.H2 :=
  OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1.transfer_is_proved
