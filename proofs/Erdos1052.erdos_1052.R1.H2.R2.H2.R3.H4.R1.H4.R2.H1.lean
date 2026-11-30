import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2 (reduction by @tsik2011-dev).
-- Credit: @timlantin
-- AI-assisted (Claude)
-- Uses, through the import chain, the balance equation prod_eq_two_mul of reduction
-- Erdos1052.erdos_1052.R1 (@adammcarter) and the lemmas two_dvd_of_isUnitaryPerfect and
-- two_pow_add_one_dvd_two_mul of reduction Erdos1052.erdos_1052.R1.H2.R2.
-- Everything follows from prod (1 + p^e) = 2n: the factor at 2 is odd, so it divides the odd
-- part and carries no 2-adic valuation; and z^e is coprime to its own factor 1 + z^e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hv : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat hv
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  refine ⟨hv, ?_, ?_, ?_⟩
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
    have hsplit : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      have h := Nat.ordProj_mul_ordCompl_eq_self n 2
      rw [hfac] at h
      calc 2 * n = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by rw [h]
        _ = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by ring
    rw [hsplit] at hd
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
    exact hcop.dvd_of_dvd_mul_left hd
  · have hsp := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hbal] at hsp
    have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
    have hprodne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne
    have h1 : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rw [hfac, add_comm]
      exact hodd
    have hL := congrArg (padicValNat 2) hsp
    rw [padicValNat.mul (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) hprodne, h1, zero_add,
      padicValNat.mul (by norm_num) hn0] at hL
    have h22 : padicValNat 2 2 = 1 := by simp
    rw [h22] at hL
    have hsum : padicValNat 2 (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
        ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
      rw [← Nat.factorization_def _ Nat.prime_two, Nat.factorization_prod hne,
        Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl (fun p _ => Nat.factorization_def _ Nat.prime_two)
    rw [← hsum, hL]
    omega
  · intro z hz _ hzsq
    have hzn : z ∣ n := dvd_trans (dvd_pow_self z (by norm_num)) hzsq
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
    have hsp := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hzmem
    rw [hbal] at hsp
    have hd : z ^ n.factorization z ∣
        (1 + z ^ n.factorization z) * ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) := by
      rw [hsp]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n z) 2
    have hcop : Nat.Coprime (z ^ n.factorization z) (1 + z ^ n.factorization z) := by
      rw [add_comm]
      simp
    exact hcop.dvd_of_dvd_mul_left hd
