import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H1 := by
  classical
  intro n hn
  dsimp only
  intro h4
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  have ha5 : 5 ≤ n.factorization 2 := five_le_two_exp hn h4
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdisj : Disjoint R P := Finset.disjoint_left.mpr fun p hr hp =>
    (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hp).2.2
  have hunion : R ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [R, P, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases h : n.factorization p = 1 <;> tauto
  let f (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  have hbw : ∏ p ∈ n.primeFactors, f p = 2 := by
    simpa only [f, one_div] using OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  have hsplit : f 2 * (∏ q ∈ R, f q) * (∏ p ∈ P, f p) = 2 := by
    have e1 := Finset.mul_prod_erase n.primeFactors f h2mem
    rw [← hunion, Finset.prod_union hdisj, ← mul_assoc] at e1
    exact e1.trans hbw
  have hP_eq : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by simp only [f, (Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hP_eq] at hsplit
  have hpow8 : (8 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
    calc
      (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha3
  have hinv8 : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 / 8 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 8) hpow8
  have hf2_le : f 2 ≤ 9 / 8 := by
    dsimp only [f]
    linarith
  have hRP_nonneg : 0 ≤ (∏ q ∈ R, f q) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp only [f]; positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul_le : f 2 * ((∏ q ∈ R, f q) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹))) ≤
      (9 / 8) * ((∏ q ∈ R, f q) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹))) :=
    mul_le_mul_of_nonneg_right hf2_le hRP_nonneg
  have hsplit' : f 2 * ((∏ q ∈ R, f q) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa only [mul_assoc] using hsplit
  have h16 : (16 / 9 : ℚ) ≤ (∏ q ∈ R, f q) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) := by linarith
  exact ⟨ha3, hsplit, h16⟩
