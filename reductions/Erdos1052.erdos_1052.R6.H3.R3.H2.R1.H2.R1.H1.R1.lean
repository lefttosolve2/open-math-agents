import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1

/-! Split the seed exponent into its dyadic and odd parts. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1

/- Bound the dyadic divisors of the exponent in the deficient case. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∃ q, q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    ∀ k : ℕ, 2 ^ k ∣ n.factorization 2 → 2 ^ k ≤ B

/- At fixed dyadic part, detect deficiency on a factor of bounded odd index. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∃ q, q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    ∀ m : ℕ, Odd m → n.factorization 2 = 2 ^ k * m →
    ∃ t q : ℕ, t ∣ m ∧ t ≤ L ∧ q ∣ 2 ^ (2 ^ k * t) + 1 ∧
      q % 24 = 17 ∧ q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1.H1 := by
  rintro ⟨B, hB⟩ hL
  choose L hlocal using hL
  let M := (Finset.range (B + 1)).sup L
  refine ⟨B * M, ?_⟩
  intro n hn ha hfour hmod hex
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization 2 ≠ 0)
  have hb := hB n hn ha hfour hmod hex k ⟨m, he⟩
  have hk : k < B + 1 := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  obtain ⟨t, q, ht, htL, hdiv, hr, hq, ho, hlt⟩ :=
    hlocal k n hn ha hfour hmod hex m hm he
  have hmpos : 0 < m := by obtain ⟨v, hv⟩ := hm; omega
  have htpos := Nat.pos_of_dvd_of_pos ht hmpos
  obtain ⟨d, hord, hd, _⟩ := ord_two_dvd_seed (Nat.prime_of_mem_primeFactors hq)
    (by omega) (Nat.mul_pos (by positivity) htpos) hdiv
  have hdle := Nat.le_of_dvd (Nat.mul_pos (by positivity : 0 < 2 ^ k) htpos) hd
  have hLM : L k ≤ M := Finset.le_sup (f := L) (Finset.mem_range.mpr hk)
  refine ⟨q, ⟨hq, hr, ho, hlt⟩, ?_⟩
  rw [hord, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact hdle.trans (Nat.mul_le_mul hb (htL.trans hLM))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1_H1_R1
