import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
import Mathlib

private lemma prime_mem_two_three_five_of_dvd_180 {p : ℕ} (hp : p.Prime) (hd : p ∣ 180) :
    p ∈ ({2, 3, 5} : Finset ℕ) := by
  have h180 : (180 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 := by decide
  rw [h180] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp.dvd_mul.mp hd with h1 | h5
  · rcases hp.dvd_mul.mp h1 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5))

private lemma five_le_two_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra hlt
  have hcases := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (Nat.lt_of_not_ge hlt)
  have hd180 : n ∣ 180 := by
    rcases hcases with rfl | rfl | rfl <;> decide
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact prime_mem_two_three_five_of_dvd_180 (Nat.prime_of_mem_primeFactors hmem)
      ((Nat.dvd_of_mem_primeFactors hmem).trans hd180)
  have hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by decide : ({2, 3, 5} : Finset ℕ).card ≤ 3)
  exact absurd (hs.trans hcard) (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3.H1 := by
  intro n hn h4
  have ha5 : 5 ≤ n.factorization 2 := five_le_two_exp hn h4
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have h32 : 2 ^ 5 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha5
  have h9 : 9 ≤ 2 ^ n.factorization 2 + 1 := by omega
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hnpos.ne').mpr le_rfl
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hpow_dvd]
    rw [pow_succ]
    ring
  rw [h2n_eq] at hdvd2n
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    refine ⟨2 ^ (n.factorization 2 - 1), ?_⟩
    have hpos_a : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
    conv_lhs => rw [hpos_a, pow_succ']
  have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact ⟨ha3, hcop.dvd_of_dvd_mul_left hdvd2n, h9⟩
