import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2
import Mathlib

private lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpm)
    have hge3 : 3 ≤ p := by have := hprime.two_le; omega
    have hfpos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hpow3 : 3 ≤ p ^ n.factorization p :=
      calc 3 ≤ p := hge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hfpos
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    have hq2 : q ≠ 2 := fun heq => h2 (heq ▸ hq)
    have hd_p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hd_q : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4 : 4 ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hpq] at hpr
      exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd_p hd_q).trans hpr
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H2 := by

  intro n z a e hn S hS hz ha he w
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2mem := two_mem_primeFactors_of_up hn
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hpos.ne'⟩
  have ha1 : 1 ≤ a := by
    rw [← ha]
    exact Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h2mem)
  have he2 : 2 ≤ e := by
    rw [← he]
    exact (hzp.pow_dvd_iff_le_factorization hpos.ne').mp hzsq
  have hsub : ({2, z} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2mem
    · exact hzmem
  have hw_dvd : w ∣ 2 * n := by
    rw [← hbal]
    have hpr := Finset.prod_dvd_prod_of_subset ({2, z} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hz2.symm, ha, he, add_comm 1 (2 ^ a), add_comm 1 (z ^ e)] at hpr
    exact hpr
  have hembed : insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q ^ 2 ∣ w) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_filter] at hq
    rcases hq with rfl | ⟨hqm, hq2, hqsq⟩
    · exact hz
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have hqsq_2n : q ^ 2 ∣ 2 * n := hqsq.trans hw_dvd
      have hcop : Nat.Coprime (q ^ 2) 2 :=
        ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_left 2
      have hqsq_n : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hqsq_2n
      exact (hS q).mpr ⟨hqp, hq2, hqsq_n⟩
  exact ⟨ha1, he2, hw_dvd, hembed⟩
