import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1

/-! Excluding exponent 512 modulo 1024 for the sole repeated odd prime 23. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul
    five_dvd_two_pow_add_one exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hS ha4 ha20 ha28 ha64 he h13 h103 h367 h823 hn127 hn1471 hbar
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h23n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h23pf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, seed2, unique, _, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 23) (by norm_num : Nat.Prime 23)) E
  have hmod : (1 + 23 ^ 512) % 19927944770561 = 0 := by
    decide +kernel
  have hd : 19927944770561 ∣ 1 + 23 ^ n.factorization 23 :=
    (Nat.dvd_iff_mod_eq_zero.mpr hmod).trans
      (one_add_pow_dvd_of_odd_mul (z := 23) he)
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 19927944770561 (by decide)
  have hq2 : q ≠ 2 := by intro h; subst q; norm_num at hqd
  have hq5 : q ≠ 5 := by intro h; subst q; norm_num at hqd
  have hq23 : q ≠ 23 := by intro h; subst q; norm_num at hqd
  have hqP := seed q hq hq2 (hnz hq23) (hqd.trans hd)
  have h5P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num))
    (five_dvd_two_pow_add_one ha4)
  have hthree : 3 ∣ q + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [Nat.add_mod, hq3])
  exact hq5 (unique 3 (by norm_num) (by norm_num) (hnz (by norm_num))
    q hqP 5 h5P hthree (by norm_num))
