import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3
-- Credit: @tomo3141592653
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2
--
-- For a unitary perfect n the product formula of reduction R2 gives ∏ (1 + p^e_p) = 2n.
-- If n were odd, every factor is even, so comparing powers of 2 leaves a single prime power q^e
-- with 1 + q^e = 2 q^e, impossible. Splitting off p = 2 then gives (1 + 2^a) ∣ 2n = 2^(a+1) m with
-- m = n / 2^a, and 1 + 2^a is odd. The evenness argument follows the merged proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H1.

namespace OMA.E1052R3H3

open OMA.R_Erdos1052_erdos_1052_R2

lemma bal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hsum

lemma one_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ n.factorization 2 := by
  have hpos : 0 < n := hn.2
  have hbal := bal hn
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
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

end OMA.E1052R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H3 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ n.factorization 2 := OMA.E1052R3H3.one_le hn
  refine ⟨ha1, ?_⟩
  have hbal := OMA.E1052R3H3.bal hn
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hbal
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hdvd : 2 ^ n.factorization 2 + 1 ∣ 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
    rw [add_comm (2 ^ n.factorization 2) 1, hbal, pow_succ, mul_assoc, mul_comm (2 : ℕ),
      ← mul_assoc, hsplit, mul_comm]
  have hnd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    omega
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd
