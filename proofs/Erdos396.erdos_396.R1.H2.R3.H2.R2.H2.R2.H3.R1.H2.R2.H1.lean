import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2
import Mathlib

-- Credit (first proof): @weed1231
-- p ^ j <= 2 (n % p ^ j) <= 2 n, so j <= log_p (2 n).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2.H1 :=
  fun _ n _ hp _ h => Nat.le_log_of_pow_le hp.one_lt (h.trans (Nat.mul_le_mul_left 2 (n.mod_le _)))
