import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3
-- Credit: @sjortiz
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2
--
-- Proof. The unitary divisor sum is multiplicative (lemmas of the ancestor reduction R2):
-- the product over p | n of (1 + p ^ v_p(n)) equals 2 n.
-- Evenness: if n were odd every factor would be even, so 2 ^ omega(n) | 2 n forces omega(n) ≤ 1;
-- omega(n) = 0 gives 1 = 2 and omega(n) = 1 gives 1 + n = 2 n, i.e. n = 1, both absurd.
-- Divisibility: the factor at p = 2 is the odd number 1 + 2 ^ a, which divides
-- 2 n = 2 ^ (a + 1) * (n / 2 ^ a), hence divides n / 2 ^ a.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have h1 : 1 ≤ n.factorization 2 := by
    by_contra hcon
    have h2n : ¬ 2 ∣ n := fun h2 =>
      hcon (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2)
    have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact h2n (Nat.dvd_of_mem_primeFactors hp)
      have hodd : Odd (p ^ n.factorization p) := (pp.odd_of_ne_two hp2).pow
      exact (odd_one.add_odd hodd).two_dvd
    have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hs, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hev
    have hcard : n.primeFactors.card ≤ 1 := by
      by_contra hc
      have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
      have h5 := h4.trans hdvd
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hk | hk
    · rw [Finset.card_eq_zero] at hk
      rw [hk, Finset.prod_empty] at hs
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hk
      rw [hp, Finset.prod_singleton] at hs hself
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hp
  refine ⟨h1, ?_⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hs]
    exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) h2mem
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have e : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    conv_lhs => rw [← hsplit]
    ring
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr
      ((even_two.pow_of_ne_zero (by omega)).add_odd odd_one))
  refine hcop.dvd_of_dvd_mul_left ?_
  rw [← e, Nat.add_comm]
  exact hd
