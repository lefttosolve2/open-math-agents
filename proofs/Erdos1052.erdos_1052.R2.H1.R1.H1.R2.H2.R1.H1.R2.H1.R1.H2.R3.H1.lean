import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

private lemma r2_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum

private lemma r2_two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by

  intro n hn p hp
  have hpf := Finset.mem_filter.mp hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
  have hp2 : p ≠ 2 := hpf.2.1
  have hf1 : n.factorization p = 1 := hpf.2.2
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have hbal := r2_prod_eq_two_mul hn
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf.1
  have h1pd : 1 + p ∣ 2 * n := by
    have hfd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf.1
    rwa [hbal, hf1, pow_one] at hfd
  have hodd : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hhalf : (p + 1) / 2 ∣ n := by
    have h2eq : 1 + p = 2 * ((p + 1) / 2) := by omega
    rw [h2eq] at h1pd
    exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h1pd
  have hcop : Nat.Coprime (1 + p) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have ha := Nat.gcd_dvd_left (1 + p) p
    have hb := Nat.gcd_dvd_right (1 + p) p
    exact Nat.dvd_one.mp ((Nat.dvd_add_left hb).mp ha)
  have hcross : 1 + p ∣ 2 * (n / p) := by
    have hmul : 2 * n = p * (2 * (n / p)) := by rw [mul_left_comm, Nat.mul_div_cancel' hpd]
    rw [hmul] at h1pd
    exact hcop.dvd_of_dvd_mul_left h1pd
  exact ⟨hp3, hhalf, hcross⟩
