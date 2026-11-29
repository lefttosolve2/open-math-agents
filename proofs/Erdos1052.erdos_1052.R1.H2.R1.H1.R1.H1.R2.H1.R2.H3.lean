import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H3
-- Credit: @DPS0340

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2.H3 := by
  intro n hn _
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
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  constructor
  · have hfac := congrArg (fun x => x.factorization 2) hbal
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
      ← Finset.add_sum_erase _ _ h2mem, hf2] at hfac
    have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha1
      rw [hb, pow_succ]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add, hunion, Finset.sum_union hdisj] at hfac
    have hP : (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card + P.card ≤
        ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨hpm, hp2, hp1⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
      rw [hp1, pow_one]
      have hge1 : 1 ≤ (1 + p).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
      split_ifs with h8 h4
      · have h8d : 2 ^ 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h8d; omega
      · omega
      · have h4d : 2 ^ 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4d; omega
      · omega
    have hQ : Q.card ≤ ∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum (fun q hq => ?_)
      obtain ⟨hqm, hq2, _⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have hev : 2 ∣ 1 + q ^ n.factorization q := by
        rw [add_comm, ← even_iff_two_dvd]; exact (hqp.odd_of_ne_two hq2).pow.add_one
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hev
    omega
  · have hself := prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
      hunion, Finset.prod_union hdisj, hf2] at hbal
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
      hunion, Finset.prod_union hdisj, hf2] at hself
    have hP1 : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm])
    have hP2 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
    rw [hP1] at hbal; rw [hP2] at hself
    have hEq : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ Q, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (p + 1)) =
        2 ^ padicValNat 2 n * (∏ q ∈ Q, q ^ n.factorization q) * (2 * ∏ p ∈ P, p) := by
      have : (1 + 2 ^ padicValNat 2 n) * ((∏ p ∈ P, (p + 1)) * ∏ q ∈ Q, (1 + q ^ n.factorization q)) =
          2 * (2 ^ padicValNat 2 n * ((∏ p ∈ P, p) * ∏ q ∈ Q, q ^ n.factorization q)) := by
        rw [hbal, hself]
      linarith
    have hQle : ∏ q ∈ Q, q ^ n.factorization q ≤ ∏ q ∈ Q, (1 + q ^ n.factorization q) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_left _ _)
    have hQpos : 0 < ∏ q ∈ Q, q ^ n.factorization q :=
      Finset.prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)
    have hPpos : 0 < ∏ p ∈ P, (p + 1) := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
    have hlt : 2 ^ padicValNat 2 n * (∏ q ∈ Q, q ^ n.factorization q) * (∏ p ∈ P, (p + 1)) <
        (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ Q, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (p + 1)) := by
      have h1 : 2 ^ padicValNat 2 n * (∏ q ∈ Q, q ^ n.factorization q) <
          (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ Q, (1 + q ^ n.factorization q)) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) hQle (lt_of_lt_of_le hQpos hQle)
      exact Nat.mul_lt_mul_of_pos_right h1 hPpos
    rw [hEq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
