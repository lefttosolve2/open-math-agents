import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H1`

By Kummer's theorem (`Nat.factorization_choose'`), for every prime `p` we have
`m.centralBinom.factorization p = #{j ∈ Ico 1 (log_p(2m) + 1) : p^j ≤ 2 * (m % p^j)}`.
Comparing prime factorizations yields `m ∣ m.centralBinom`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H1 := by
  intro m hm hcarry
  refine (Nat.factorization_prime_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mp ?_
  intro p hp
  by_cases hdiv : p ∣ m
  · rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
    simpa only [← two_mul] using hcarry p hp hdiv
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _
