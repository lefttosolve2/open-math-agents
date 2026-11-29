import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R1
import Mathlib

namespace OMA.ProofR4H2R2H2R1

private lemma even_and_fermat_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have ha : 0 < padicValNat 2 n := by
    by_contra h0
    have ha0 : padicValNat 2 n = 0 := by omega
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [ha0] at hcard
    have hnot2 : 2 ∉ n.primeFactors := by
      intro h2
      have := Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h2)
      rw [Nat.factorization_def _ Nat.prime_two] at this
      omega
    have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp hpeq
      subst hpeq
      exact hnot2 hp
    rw [hfilt] at hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
      have hn1 : n = 1 := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne', hempty]
        simp
      rw [hn1] at hprod
      simp at hprod
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hne0 : n.factorization p ≠ 0 :=
        (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
      have hpe : 2 ≤ p ^ n.factorization p :=
        hpp.two_le.trans (Nat.le_self_pow hne0 p)
      have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
      rw [hp, Finset.prod_singleton] at hself
      rw [hp, Finset.prod_singleton] at hprod
      rw [hself] at hprod
      omega
  refine ⟨ha, ?_⟩
  have h2dvd : 2 ∣ n := by
    by_contra hnot
    rw [padicValNat.eq_zero_of_not_dvd hnot] at ha
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  rw [hprod, Nat.factorization_def _ Nat.prime_two] at hsplit
  have hpowdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hn_eq : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' hpowdvd).symm
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
    calc
      2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n)
          = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by rw [pow_succ']; ring
      _ = 2 * n := by rw [← hn_eq]
      _ = (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
        hsplit.symm
      _ = (2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
        ring
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    refine Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ?_)
    have hev : Even (2 ^ padicValNat 2 n) := even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne')
    exact hev.add_one
  exact hcop.dvd_of_dvd_mul_left hdvd

end OMA.ProofR4H2R2H2R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R1.H1 :=
  fun _ hn => OMA.ProofR4H2R2H2R1.even_and_fermat_dvd hn
