import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R1
import Mathlib

-- Step PierpontPrime.infinitely_many_pierpont_primes.R1.H2: the reduction file already proves this hypothesis as transfer_is_proved.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.H2 := by
  exact OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.transfer_is_proved
