import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => t ≠ 2 ∧ ∃ x ∈ n.primeFactors,
      t ∣ 1 + x ^ n.factorization x ∧ t ∣ n.factorization x)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => t ≠ 2 ∧ ∃ x ∈ n.primeFactors,
      t ∣ 1 + x ^ n.factorization x ∧ x ^ (t - 1) ≡ 1 [MOD t ^ 2])).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hd he
  specialize hA n hn hc r q p hr hr2 hq hq2 hp hm hd he
  specialize hB n hn hc r q p hr hr2 hq hq2 hp hm hd he
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add hA hB) 1)
  apply le_trans _ (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  apply le_trans _ (Finset.card_insert_le 2 _)
  apply Finset.card_le_card
  intro t ht
  by_cases htwo : t = 2
  · exact Finset.mem_insert.mpr (Or.inl htwo)
  apply Finset.mem_insert_of_mem
  obtain ⟨htn, x, hxn, hs⟩ := Finset.mem_filter.mp ht
  have hx := (Nat.prime_of_mem_primeFactors hxn).factorization_pos_of_dvd
    hn.2.ne' (Nat.dvd_of_mem_primeFactors hxn)
  have htdiv := (dvd_pow_self t (by decide : 2 ≠ 0)).trans hs
  rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.exponent_or_wieferich
    (Nat.prime_of_mem_primeFactors htn) htwo hx.ne' hs with hdvd | hmod
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htn, htwo, x, hxn, htdiv, hdvd⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htn, htwo, x, hxn, htdiv, hmod⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
