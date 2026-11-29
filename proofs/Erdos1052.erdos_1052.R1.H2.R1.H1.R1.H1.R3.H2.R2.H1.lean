import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R2.H1
-- Credit: @DPS0340

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro n hn hnsq
  dsimp only
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := by
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2dvd : 2 ∣ n := by
      by_contra h2nd
      have h2not : 2 ∉ n.primeFactors := fun hm => h2nd (Nat.dvd_of_mem_primeFactors hm)
      have hbal := prod_eq_two_mul hn
      have hfac := congrArg (fun x => x.factorization 2) hbal
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
        Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h2nd, add_zero] at hfac
      have hcard_le : n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        have hev : 2 ∣ 1 + p ^ n.factorization p := by
          rw [add_comm, ← even_iff_two_dvd]; exact (hpp.odd_of_ne_two hp2).pow.add_one
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hev
      have hle1 : n.primeFactors.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
        rw [hemp, Finset.prod_empty] at hbal; omega
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hself := prod_primeFactors_pow_self hn0
        rw [hp_eq, Finset.prod_singleton] at hbal hself
        have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hpe_pos : 1 ≤ n.factorization p :=
          hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
        have hge2 : 2 ≤ p ^ n.factorization p :=
          le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
        omega
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have h2mem : 2 ∈ n.primeFactors := by
    have h2d : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans (pow_padicValNat_dvd (p := 2) (n := n))
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro p hP hQ
    exact (Finset.mem_filter.mp hQ).2.2 (Finset.mem_filter.mp hP).2.2
  have hunion : n.primeFactors.erase 2 = P ∪ Q := by
    ext p; simp only [P, Q, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]; tauto
  have hbal := prod_eq_two_mul hn
  have hfac := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hfac
  have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha1
    rw [hb, pow_succ]; omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add, hunion, Finset.sum_union hdisj] at hfac
  have hP_congr : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ P, (p + 1).factorization 2 :=
    Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm])
  rw [hP_congr] at hfac
  have hQge2 : ∀ q ∈ Q, 2 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hqm, _, hqne1⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hpos := hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqm)
    omega
  have hQv2 : ∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hqm, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hev : 2 ∣ 1 + q ^ n.factorization q := by
      rw [add_comm, ← even_iff_two_dvd]; exact (hqp.odd_of_ne_two hq2).pow.add_one
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hev
  have hQcard : 1 ≤ Q.card := by
    rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hnsq
    obtain ⟨p, hp_neg⟩ := hnsq
    rw [Classical.not_imp, Classical.not_not] at hp_neg
    obtain ⟨hp, hppm⟩ := hp_neg
    have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hp2n : p ^ 2 ∣ n := by
      have : p * p ∣ n := hppm.trans (Nat.div_dvd_of_dvd hdvd2)
      rwa [sq]
    have hpne2 : p ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ n / 2 ^ padicValNat 2 n := (dvd_mul_right 2 2).trans hppm
      have hpow : 2 ^ (padicValNat 2 n + 1) ∣ n := by
        rw [pow_succ]; exact Nat.mul_dvd_of_dvd_div hdvd2 h2m
      exact pow_succ_padicValNat_not_dvd hn0 hpow
    have hle : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2n
    have hpQ : p ∈ Q := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans hp2n, hn0⟩, hpne2, by omega⟩
    exact Finset.card_pos.mpr ⟨p, hpQ⟩
  exact ⟨by omega, hQcard, hQge2, hQv2⟩
