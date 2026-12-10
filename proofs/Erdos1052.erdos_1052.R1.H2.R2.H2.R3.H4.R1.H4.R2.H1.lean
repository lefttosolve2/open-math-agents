import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

/-! Proof of `Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H1`. -/

-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hne1 : n ≠ 1 := by
      intro h1
      rw [h1] at hprod
      simp at hprod
    have hne_emp : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨q, hq⟩ := hne_emp
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqne2 : q ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
    have h2_fac : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := hqodd.pow (n := n.factorization q)
      exact ⟨k + 1, by omega⟩
    have hcard_ge2 : ∃ q2 ∈ n.primeFactors, q2 ≠ q := by
      by_contra hno
      push Not at hno
      have hpf_eq : n.primeFactors = {q} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => hno p hp, fun hp => hp ▸ hq⟩
      rw [hpf_eq, Finset.prod_singleton] at hprod
      have hneq : n = q ^ n.factorization q := by
        have hself := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hself
        exact hself.symm
      have hqpow : 1 < q ^ n.factorization q := by
        have := hqprime.one_lt
        have he : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hqprime hn0 (Nat.dvd_of_mem_primeFactors hq)
        exact one_lt_pow₀ this he.ne'
      linarith
    obtain ⟨q2, hq2, hq2ne⟩ := hcard_ge2
    have hq2prime : q2.Prime := Nat.prime_of_mem_primeFactors hq2
    have hq2odd : Odd q2 := hq2prime.odd_of_ne_two (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq2))
    have h2_fac2 : 2 ∣ 1 + q2 ^ n.factorization q2 := by
      obtain ⟨k, hk⟩ := hq2odd.pow (n := n.factorization q2)
      exact ⟨k + 1, by omega⟩
    have hsub : ({q, q2} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4_prod : 4 ∣ 2 * n := by
      rw [← hprod]
      have hmul4 : 4 ∣ (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) :=
        mul_dvd_mul h2_fac h2_fac2
      have hpair : (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) =
          ∏ p ∈ ({q, q2} : Finset ℕ), (1 + p ^ n.factorization p) :=
        (Finset.prod_pair (f := fun p => 1 + p ^ n.factorization p) hq2ne.symm).symm
      rw [hpair] at hmul4
      exact dvd_trans hmul4 (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    obtain ⟨m, hm⟩ := h4_prod
    exact hodd ⟨m, by omega⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h1le : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h
    obtain ⟨a, ha⟩ := h2p
    obtain ⟨b, hb⟩ := h
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hfac_dvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [← hprod, add_comm]
      exact Finset.dvd_prod_of_mem _ h2mem
    have h2pow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    have hmul_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
    rw [hmul_eq] at hfac_dvd
    have hnot2 : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [add_comm]
      exact hodd2
    have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm.pow_right _
    rw [← hfac2]
    exact hcop.dvd_of_dvd_mul_left hfac_dvd
  · have hsplit : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
      rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
    have hfac_eq := congrArg (fun x : ℕ => x.factorization 2) hsplit
    have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hne_prod : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      (Finset.prod_pos fun p _ => by positivity).ne'
    rw [Nat.factorization_mul hne1 hne_prod, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd2, zero_add,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm 1] at hfac_eq
    simpa only [Nat.factorization_def _ Nat.prime_two] using hfac_eq
  · intro z hz _ hz2
    have hzdvd : z ∣ n := dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) hz2
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzdvd, hn0⟩
    have hsplit : (1 + z ^ n.factorization z) *
        ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) = 2 * n := by
      rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hzmem, hprod]
    have hzpow : z ^ n.factorization z ∣ n := Nat.ordProj_dvd n z
    have h2n : 2 * n = z ^ n.factorization z * (2 * (n / z ^ n.factorization z)) := by
      calc
        2 * n = 2 * (z ^ n.factorization z * (n / z ^ n.factorization z)) := by
          rw [Nat.mul_div_cancel' hzpow]
        _ = z ^ n.factorization z * (2 * (n / z ^ n.factorization z)) := by ring
    rw [h2n] at hsplit
    have hcop : (z ^ n.factorization z).Coprime (1 + z ^ n.factorization z) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left ⟨2 * (n / z ^ n.factorization z), hsplit⟩
