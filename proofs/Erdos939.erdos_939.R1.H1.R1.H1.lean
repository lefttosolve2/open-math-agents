import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1
import Mathlib

-- READY step Erdos939.erdos_939.R1.H1.R1.H1 | PR 125560 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1_H1_R1.H1 := by
  intro n hn
  constructor
  · intro hfull
    refine ⟨n.factorization.prod (fun p e => p ^ (e / 4)),
      n.factorization.prod (fun p e => p ^ (e % 4)), ?_, ?_, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      rw [Finsupp.prod, Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa using hp)).ne_zero
    · apply Nat.pos_of_ne_zero
      rw [Finsupp.prod, Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa using hp)).ne_zero
    · rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpf : p ∈ n.primeFactors := by simpa using hp
      have h4 : p ^ 4 ∣ n := hfull p hpf
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hle : 4 ≤ n.factorization p :=
        (hpp.pow_dvd_iff_le_factorization hn.ne').mp h4
      rw [← pow_mul]
      apply pow_dvd_pow
      omega
    · rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn.ne']
      rw [Finsupp.prod]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  · rintro ⟨a, u, ha, hu, hdu, rfl⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpa : p ∣ a := by
      rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
      · exact hpp.dvd_of_dvd_pow h
      · exact hpp.dvd_of_dvd_pow (h.trans hdu)
    exact (pow_dvd_pow_of_dvd hpa 4).trans (dvd_mul_right _ _)
