import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1

-- Step Erdos7.erdos_7.R2.H1.R1.H1: hypothesis H1 of reduction Erdos7.erdos_7.R2.H1.R1
-- Witness: M = 25, p = 3, q = 7, h1 = h2 = 0.
-- 25 is odd, 3 and 7 are primes coprime to 25, and 25 has 3 divisors (1,5,25),
-- so (25.divisors.erase 1).card = 2 > 0 = (p - 2) * 0 = (q - 2) * 0.
theorem OMA.solution : OMA.R_Erdos7_erdos_7_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos7_erdos_7_R2_H1_R1.H1
  refine ⟨25, 3, 7, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
