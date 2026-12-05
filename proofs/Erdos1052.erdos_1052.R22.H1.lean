import OMAReductions.R_Erdos1052_erdos_1052_R22
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R22.H1 := by
  intro n hn h
  have hf0 : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
  refine ⟨?_, ?_, ?_⟩
  · ext q
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨p, hp, hq2, hq⟩
      refine ⟨hq2, ?_⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hd : q ∣ 2 * n := h ▸ (Nat.dvd_of_mem_primeFactors hq).trans (Finset.dvd_prod_of_mem _ hp)
      rcases (Nat.Prime.dvd_mul hqp).mp hd with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2) hq2
      · exact Nat.mem_primeFactors.mpr ⟨hqp, h2, hn.ne'⟩
    · rintro ⟨hq2, hq⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        h ▸ (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left n 2)
      obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp hd
      exact ⟨p, hp, hq2, Nat.mem_primeFactors.mpr ⟨hqp, hdp, hf0 p hp⟩⟩
  · intro p hp hmem
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hmem
    have ha : n.factorization p ≠ 0 :=
      (hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
    have hpow : p ∣ p ^ n.factorization p := dvd_pow_self p ha
    rw [add_comm] at hpd
    have h1 : p ∣ 1 := (Nat.dvd_add_right hpow).mp hpd
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro p _
    set m := 1 + p ^ n.factorization p with hm
    have hm0 : m ≠ 0 := by omega
    constructor
    · intro he
      apply Nat.eq_pow_of_factorization_eq_single hm0
      ext q
      by_cases hq : q = 2
      · subst hq; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
        by_contra hne
        have h3 : q ∈ m.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
        have h4 : q ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq, h3⟩
        rw [he] at h4
        simp at h4
    · intro he
      rw [he]
      ext q
      simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hq2 hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp this)
