import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41

/-!
If the smallest odd prime factor of a unitary perfect number occurs once,
its successor divides twice the number. Any odd prime dividing that successor
would therefore be a smaller odd prime factor of the same number.
-/

private lemma odd_prime_divisor_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ p + 1) : q < p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hmul : q ∣ 2 * (k + 1) := by
    rwa [show 2 * (k + 1) = p + 1 by omega]
  have hhalf : q ∣ k + 1 :=
    (hq.dvd_mul.mp hmul).resolve_left (fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))
  have hle := Nat.le_of_dvd (Nat.succ_pos k) hhalf
  have hpgt := hp.one_lt
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hsucc : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have hfactor := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using hfactor
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq hdiv
  by_contra hq2
  have hqn : q ∣ n :=
    (hq.dvd_mul.mp (hdiv.trans hsucc)).resolve_left (fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))
  have hle := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq2
  exact (odd_prime_divisor_lt (Nat.prime_of_mem_primeFactors hp) hp2 hq hq2 hdiv).not_ge hle

