import OMAReductions.R_oeis_a179295_R1
-- Step oeis-a179295.R1.H1: hypothesis H1 of reduction oeis-a179295.R1

/-!
A finite check: each prime `p ≤ 400` has a prime `q` among a few small primes with `p + q + 1`
prime; `norm_num` tries them in turn and refutes primality of the other values.
-/

theorem OMA.solution : OMA.R_oeis_a179295_R1.H1 := by
  intro p hp h
  interval_cases p <;> first
    | (use 5; norm_num; done) | (use 3; norm_num; done) | (use 11; norm_num; done)
    | (use 7; norm_num; done) | (use 13; norm_num; done) | (use 2; norm_num; done)
    | (use 23; norm_num; done) | (use 29; norm_num; done) | norm_num at h
