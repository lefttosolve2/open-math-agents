import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3
-- Credit: @HomelessNoodles

/-
* S is nonempty: the odd part n / 2 ^ a is not squarefree, so some prime p has p * p dividing it.
  The odd part is not divisible by 2, so p is odd, and p ^ 2 divides n, so p is in S.
* The balance equation (product of 1 + q ^ e over the prime powers exactly dividing n equals 2 n)
  has the odd factor 2 ^ a + 1 at q = 2, which therefore divides n; its prime factors divide n and
  are odd.
* With x = 2 ^ (-a) > 0 and P the odd abundancy product, (1 + x) P = 2 and P > 0, so P < 2.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H2 := by
  intro n hn hsq ha S hS hid
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have ha0 : padicValNat 2 n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- S is nonempty
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hm : n / 2 ^ padicValNat 2 n = ordCompl[2] n := by rw [hfac]
    rw [hm, Nat.squarefree_iff_prime_squarefree] at hsq
    push_neg at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hn0 ((dvd_mul_right 2 2).trans hpp)
    refine ⟨p, (hS p).mpr ⟨hp, hp2, ?_⟩⟩
    rw [pow_two]
    exact hpp.trans (Nat.ordCompl_dvd n 2)
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2n : 2 ∣ n := (dvd_pow_self 2 ha0).trans pow_padicValNat_dvd
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hcomp : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hprod, ← hfac]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
      Even.add_one ((Nat.even_pow' ha0).mpr even_two)
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := Nat.coprime_two_right.mpr hodd
    have hdn : 2 ^ padicValNat 2 n + 1 ∣ n := by
      rw [add_comm] at hcop
      rw [add_comm]
      exact hcop.dvd_of_dvd_mul_left hcomp
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      have h2odd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
        rw [← even_iff_two_dvd]
        exact Nat.not_even_iff_odd.mpr hodd
      exact h2odd hqd
    · exact Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hdn, hn0⟩
  · set P := ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) with hP
    have hP0 : 0 < P := Finset.prod_pos (fun p _ => by positivity)
    have hx : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    nlinarith [hid, hx, hP0, mul_pos hx hP0]
