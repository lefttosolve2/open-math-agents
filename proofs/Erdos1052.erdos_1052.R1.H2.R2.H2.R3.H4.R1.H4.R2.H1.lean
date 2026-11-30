import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H1
-- Credit: @tsik2011-dev

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ padicValNat 2 n := by
    by_contra h0
    have hf2 : n.factorization 2 = 0 := by omega
    have h2_not_dvd : ¬ 2 ∣ n := by
      intro hd
      have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
      omega
    have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
    have hne : n ≠ 1 := by
      rintro rfl
      simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
    have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hv_lhs : n.primeFactors.card ≤
        (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
      calc
        n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
          have hodd : Odd (p ^ n.factorization p) :=
            ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
          have heven : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨t, ht⟩ := hodd
            exact ⟨t + 1, by omega⟩
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
    have hv_rhs : (2 * n).factorization 2 = 1 := by
      rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, hf2, add_zero]
    rw [hbal, hv_rhs] at hv_lhs
    have hcard1 : n.primeFactors.card = 1 := by
      have := Finset.card_pos.mpr hpf_ne
      omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
    have hn_eq : n = q ^ n.factorization q := by
      have hself := (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne').symm
      rw [hq_eq, Finset.prod_singleton] at hself
      exact hself
    rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
    omega
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsplit : (1 + 2 ^ padicValNat 2 n) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_pf]
    exact hbal
  have h2odd : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
    have hdiv : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hnmul : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hdiv]
    have hdvd_mul : 2 ^ padicValNat 2 n + 1 ∣
        2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [hnmul, ← hsplit, add_comm (2 ^ padicValNat 2 n) 1]
      exact dvd_mul_right _ _
    have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      have h2dvd : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      omega
    exact (hcop2.pow_right _).dvd_of_dvd_mul_left hdvd_mul
  have hsum_val : ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
    have hval := congrArg (fun m : ℕ => m.factorization 2) hsplit
    have hneE : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    rw [Nat.factorization_mul (by positivity) hneE, Finsupp.add_apply,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac2] at hval
    have h2a_odd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      intro hd
      have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left h2a).mpr hd)
    rw [Nat.factorization_eq_zero_of_not_dvd h2a_odd, zero_add] at hval
    have hcongr : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) :=
      Finset.sum_congr rfl fun _ _ => Nat.factorization_def _ Nat.prime_two
    rw [← hcongr, hval, add_comm]
  refine ⟨ha1, h2odd, hsum_val, ?_⟩
  intro z hz _ hsq
  have hzd : z ∣ n := (dvd_pow_self z two_ne_zero).trans hsq
  have hz_pf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzd, hpos.ne'⟩
  have hsplit_z : (1 + z ^ n.factorization z) *
      (∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p)) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hz_pf]
    exact hbal
  have hz_dvd_2n : z ^ n.factorization z ∣ 2 * n :=
    (Nat.ordProj_dvd n z).trans (dvd_mul_left n 2)
  have hz_dvd_mul : z ^ n.factorization z ∣ (1 + z ^ n.factorization z) *
      ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) := by
    rw [hsplit_z]
    exact hz_dvd_2n
  have hcop_z : Nat.Coprime (z ^ n.factorization z) (1 + z ^ n.factorization z) :=
    Nat.coprime_of_dvd fun p hp h1 h2 =>
      hp.not_dvd_one ((Nat.dvd_add_iff_left h1).mpr h2)
  exact hcop_z.dvd_of_dvd_mul_left hz_dvd_mul
