import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3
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

private lemma pow_mod_four_eq_three {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) :
    q ^ e % 4 = 3 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    have heq : q ^ (2 * (k + 1) + 1) = q ^ (2 * k + 1) * (q * q) := by ring
    calc
      q ^ (2 * (k + 1) + 1) % 4 = (q ^ (2 * k + 1) * (q * q)) % 4 := by rw [heq]
      _ = ((q ^ (2 * k + 1) % 4) * ((q % 4) * (q % 4) % 4)) % 4 := by rw [Nat.mul_mod, Nat.mul_mod q q]
      _ = 3 := by rw [ih, hq]

private lemma one_le_fac2_one_add_odd {m : ℕ} (hm : Odd m) :
    1 ≤ (1 + m).factorization 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hd : 2 ^ 1 ∣ 1 + (2 * k + 1) := ⟨k + 1, by ring⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3.H1 := by
  classical
  intro n hn
  dsimp only
  intro h4
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  have ha5 : 5 ≤ n.factorization 2 := five_le_two_exp hn h4
  have ha3 : 3 ≤ n.factorization 2 := by omega
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdisj : Disjoint R P := Finset.disjoint_left.mpr fun p hr hp =>
    (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hp).2.2
  have hunion : R ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [R, P, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases h : n.factorization p = 1 <;> tauto
  have hodd_seed : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hpos_a : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
    have heq : 1 + 2 ^ n.factorization 2 = 1 + 2 * 2 ^ (n.factorization 2 - 1) := by
      conv_lhs => rw [hpos_a, pow_succ']
    omega
  have hseed_fac0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hodd_seed
  have hrhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) := by
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),
      ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem,
      hseed_fac0, zero_add, ← hunion, Finset.sum_union hdisj]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by simp only [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hbal2 : n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) := by
    rw [← hrhs, ← hsum, hlhs]
  refine ⟨ha3, hbal2, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hm, hq2, _⟩ := Finset.mem_filter.mp hq
    exact one_le_fac2_one_add_odd (((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hq2).pow)
  · intro p hp
    obtain ⟨hm, hp2, _⟩ := Finset.mem_filter.mp hp
    exact one_le_fac2_one_add_odd ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hp2)
  · intro q _hq hmod3 hodd_e
    have hm4 : q ^ n.factorization q % 4 = 3 := pow_mod_four_eq_three hmod3 hodd_e
    have hd4 : 2 ^ 2 ∣ 1 + q ^ n.factorization q := ⟨(1 + q ^ n.factorization q) / 4, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd4
