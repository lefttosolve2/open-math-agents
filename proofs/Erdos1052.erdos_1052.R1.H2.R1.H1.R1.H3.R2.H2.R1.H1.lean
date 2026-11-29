import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1

For an odd prime `p`, `1 + p` is even; it is divisible by `4` when `p % 4 = 3`, and it is
`2` times an odd number when `p % 4 = 1`. The 2-adic exponent is read off through
`Nat.Prime.pow_dvd_iff_le_factorization`.
-/

namespace ProofE1052R1H3R2H2R1H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have h2 : p % 2 ≠ 0 := fun h => by
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hne : 1 + p ≠ 0 := by omega
  have key := fun k : ℕ => (Nat.prime_two.pow_dvd_iff_le_factorization (k := k) hne)
  refine ⟨(key 1).mp (by norm_num; omega), fun h => (key 2).mp (by norm_num; omega), fun h => ?_⟩
  apply le_antisymm
  · by_contra hc
    have := (key 2).mpr (by omega)
    norm_num at this
    omega
  · exact (key 1).mp (by norm_num; omega)


end ProofE1052R1H3R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 :=
  ProofE1052R1H3R2H2R1H1.h1

